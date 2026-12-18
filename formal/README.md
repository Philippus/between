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

## Differential check: tying the model to the Scala code

The relation and operation definitions in the specs are copies of `Interval.scala`. To catch transcription
mistakes, `src/test/scala/.../DifferentialSpec.scala` runs the **real library** on all 100 pairs of intervals
with endpoints in 0..4 and 70 (interval, point) cases, covering every public method and alias (`endedBy`,
`precededBy`, ...), `findRelation`, `Relation.apply`/`inverse`, `Relation.full/dur/con/concur` and all 169
entries of the real `transitivityTable`. It renders the results as `lean/Between/Golden.lean`.
`lean/Between/Differential.lean` then evaluates the Lean model on the same inputs, and the kernel checks
that every value is identical (`pairs_match`, `points_match`, `inverse_match`, `sets_match`, `table_match`).

- `sbt test` fails if `Golden.lean` is stale. After changing `Interval.scala` or `Relation.scala`, regenerate
  with `UPDATE_GOLDEN=1 sbt test`, then run `lake build`: a behavior change that the model does not follow
  makes the Lean build fail.
- `gen.py` also parses `full` and `concur` from `Relation.scala`, so the transitivity table and the Lean and
  Apalache specs are regenerated from the source and not from a hand copy.

## Other endpoint types

The proofs are about `T = Int`. `src/test/.../OrderIsomorphismSpec.scala` extends them to other types: for each
ordering it checks that `Interval[T]` returns exactly what `Interval[Int]` returns once every endpoint is replaced by
its rank in the ordering, for every method and alias. It covers `Double` (the default total ordering, where
`-0.0 < 0.0` and `NaN` is largest, and the IEEE ordering), `Float`, `java.math.BigDecimal` (equal values at
different scales), Scala `BigDecimal` and `String`. Because the `Int` behavior is what the Lean model reproduces
(`Golden.lean`), this transfers the guarantees to those types on the tested grid. This test found a real bug: the
code compared some endpoints with `==` instead of the `Ordering`, which broke the relation algebra for `Double`
and `Float` (fixed in #337).

## Scope

Results are proven for `T = Int`. For other endpoint types they rest on `OrderIsomorphismSpec`, a finite test, and
not on a proof; a type with an `Ordering` that is not a total preorder is not covered. Both the differential check
and the order-isomorphism test compare on a finite grid (endpoints 0..4 for `Int`), which covers every ordering
pattern of two intervals and a point but is not a proof of equivalence. `Interval`'s own case-class `==` and
`hashCode` use `==` on the endpoints, so two intervals with a `NaN` endpoint are not `==`; the relation methods are
not affected. The specs model the Scala code, they do not execute it. `Option` results are modeled as 0/1-element
sets in Apalache and `Option` in Lean. `Set[Interval]` from `minus` is a `List` in Lean and a set of tuples in
Apalache. Not modeled: `Relation.constraints` (a flat-map of the transitivity table) and `toString`.
