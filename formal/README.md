# Formal checks of the Allen interval algebra

Machine-checked properties of `Interval` / `Relation`, over **integer endpoints**.
`gen.py` parses `transitivityTable` out of `Relation.scala`, so the specs follow the code.

## Running the checks by hand

Prerequisites: JDK 21 or later (Apalache 0.63.0 is compiled for Java 21) and Python 3,
[Apalache 0.63.0](https://github.com/apalache-mc/apalache/releases/tag/v0.63.0) and
[elan](https://github.com/leanprover/elan), which installs Lean 4.19.0 from `formal/lean/lean-toolchain`
on first use. No Mathlib is needed.

```sh
# 1. Apalache: unpack the release anywhere, e.g.
mkdir -p ~/tools/apalache-0.63.0 && cd ~/tools/apalache-0.63.0
gh release download v0.63.0 -R apalache-mc/apalache -p apalache.tgz && tar xzf apalache.tgz
export APALACHE=$HOME/tools/apalache-0.63.0/apalache/bin/apalache-mc

# 2. Lean: install elan (any toolchain), then lake picks Lean 4.19.0 by itself
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
```

Everything at once (from the repository root):

```sh
formal/run.sh     # regenerate specs, run the Apalache modules, build the Lean proofs
```

Or step by step:

```sh
python3 -I formal/gen.py          # regenerate table.json, Table.tla, Table.lean; prints "UNTIGHT [] UNSOUND []"

cd formal/apalache
$APALACHE check --length=0 --init=Init --next=Next \
  --inv=ExactlyOne,InverseOk,InverseInvolutive,TableSound,TableTotal Allen.tla
$APALACHE check --length=0 --init=Init --next=Next \
  --inv=OpsValid,SpanLeast,GapOk,InterOk,UnionOk,MinusOk,ChopOk AllenOps.tla
$APALACHE check --length=0 --init=Init --next=Next \
  --inv=EnclosesOk,PointPos,WithOk,ClampOk AllenPoints.tla
# expect: "The outcome is: NoError" and "EXITCODE: OK" for all three

cd ../lean && lake build          # expect: "Build completed successfully."
```

A violated invariant makes Apalache print `state invariant N violated` and write a counterexample
under `formal/apalache/_apalache-out/`. A wrong proof makes `lake build` fail with the offending line.
To see the checks fail, edit one entry in `formal/lean/Between/Table.lean` or `formal/apalache/Table.tla`
(for example drop `m` from `(o, o)`) and rerun; `python3 -I formal/gen.py` restores it. Regenerating overwrites
manual edits to the generated files.

## What is checked

| Property | Apalache | Lean (`lean/Between/`) |
|---|---|---|
| exactly one of the 13 relations holds (`findRelation`'s `.get` is safe) | `ExactlyOne` | `exactly_one` |
| `inverse` is the converse relation and an involution | `InverseOk`, `InverseInvolutive` | `inverse_holds`, `inverse_inverse` |
| `transitivityTable` is sound (never omits a possible relation) | `TableSound` | `table_sound` |
| `transitivityTable` is tight (lists no impossible relation) | – | `table_tight` (409 kernel-checked witnesses) |
| table covers all 13 x 13 pairs | `TableTotal` | total by construction |
| `span` is the least enclosing interval; its unchecked constructor is valid | `SpanLeast`, `OpsValid` | `span_least`, `span_encloses` |
| `gap` exists iff `<` or `>`; it abuts both and has the stated endpoints | `GapOk` | `gap_some_iff`, `gap_spec` |
| `intersection` is the greatest common sub-interval, and exists iff one does | `InterOk` | `intersection_some_iff`, `intersection_greatest`, `intersection_encloses` |
| `union` exists iff there is no gap, and then equals `span` | `UnionOk` | `union_some_iff`, `union_eq_span` |
| `minus`: pieces lie in `this`, avoid `s`, are pairwise disjoint, are maximal, and the result is empty iff `this` is enclosed by `s`; pieces built with `new Interval` are valid | `MinusOk`, `OpsValid` | `minus_enclosed`, `minus_disjoint`, `minus_pairwise`, `minus_covers`, `minus_nil_iff` |
| `chop` splits at `p` into two intervals that meet | `ChopOk` | `chop_some_iff`, `chop_spec` |
| `encloses` is the converse of `enclosedBy` | `EnclosesOk` | `encloses_iff` |
| `before(p)` / `contains(p)` / `after(p)`: exactly one holds; `after`/`before` mean every point of the interval is greater/less than `p` | `PointPos` | `point_trichotomy`, `afterPt_iff`, `beforePt_iff` |
| `with-` / `with+` exist iff the result is valid, set one endpoint, and are the identity at the current endpoint | `WithOk` | `withMinus_some_iff`, `withPlus_some_iff`, `withMinus_spec`, `withPlus_spec`, `withMinus_self`, `withPlus_self` |
| `clamp` lands in the interval, fixes exactly its points, is idempotent, monotone, and returns a nearest point | `ClampOk` | `clamp_contains`, `clamp_eq_iff`, `clamp_idem`, `clamp_mono`, `clamp_nearest` |

## Scope

Results hold for `T = Int`, not for an arbitrary `Ordering[T]`. The specs model the Scala code, they do
not execute it: `gen.py` ties the transitivity table to `Relation.scala`, but the relation and operation
definitions in `Allen.tla`, `AllenOps.tla`, `AllenPoints.tla`, `Defs.lean` and `Ops.lean` are hand-copied from `Interval.scala`.
`Option` results are modeled as 0/1-element sets in Apalache and `Option` in Lean. `Set[Interval]` from
`minus` is a `List` in Lean and a set of tuples in Apalache. The aliases (`before`, `precedes`, `meets`, ...) are not modeled separately, since they are one-line delegations.
