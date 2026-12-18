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
$APALACHE check --length=0 --init=Init --next=Next \
  --inv=M1,M2,BetweenOk,ML1,ML2,ML3,M3,M4,M5 AllenAxioms.tla
# expect: "The outcome is: NoError" and "EXITCODE: OK" for all four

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
| composition of general relations (`comp`, the union of table entries) is associative, `e` is its identity, and it distributes over union | – | `comp_assoc`, `comp_eq_left`, `comp_eq_right`, `comp_union_left`, `comp_union_right` (basic relations: `table_assoc`, `table_eq_left`, `table_eq_right`) |
| converse of a composition: `!(r.s) = !s.!r`, and converse is an involution | – | `table_converse`, `conv_comp`, `conv_conv` |
| inference: if `A` holds between `t` and `u` and `B` between `u` and `v`, then `A.B` holds between `t` and `v`, and every member of `A.B` is realized by such intervals; so a chain `r1, ..., rn` (n >= 1) implies `r1.....rn`; see Scope for what tightness means over `Int` | – | `comp_sound`, `comp_tight`, `chain_sound` |
| `before(p)` / `contains(p)` / `after(p)`: exactly one holds; `after`/`before` mean every point of the interval is greater/less than `p` | `PointPos` | `point_trichotomy`, `afterPt_iff`, `beforePt_iff` |
| `with-` / `with+` exist iff the result is valid, set one endpoint, and are the identity at the current endpoint | `WithOk` | `withMinus_some_iff`, `withPlus_some_iff`, `withMinus_spec`, `withPlus_spec`, `withMinus_self`, `withPlus_self` |
| `clamp` lands in the interval, fixes exactly its points, is idempotent, monotone, and returns a nearest point | `ClampOk` | `clamp_contains`, `clamp_eq_iff`, `clamp_idem`, `clamp_mono`, `clamp_nearest` |

## The Allen-Hayes Meets axioms

`AxiomSpec.scala` tests the `Meets` axioms of "Moments and Points in an Interval-Based Temporal Logic" (M1-M5, ML1-ML3,
M4.1) on random `Instant` intervals. `lean/Between/Axioms.lean` proves each one for every interval with integer
endpoints, with `Meets` the library's `m` relation, and `apalache/AllenAxioms.tla` checks the universal ones
over all integers.

| Axiom | Lean | Apalache |
|---|---|---|
| M1 meeting place is unique | `M1` | `M1` |
| M2 exactly one of: `i` meets `l`, `i : m : l`, `k : n : j` | `M2` | `M2`, `BetweenOk` |
| M3 time does not start or stop | `M3` | `M3` |
| M4 a run `m : i : j : n` has a spanning period `k` with `m : k : n` | `M4`, `M4_all` | `M4` |
| M4.1 ordered union `i + j` sits between `m` and `n` | `M4_1` | `M4` |
| M5 only one period between two meeting places | `M5` | `M5` |
| ML1-ML3 no period meets itself, `meets` is asymmetric, no `i : m : i` | `ML1`, `ML2`, `ML3` | `ML1`, `ML2`, `ML3` |

Notes:
- **M5 is one-directional.** The axiom is an implication: `((i : j : l) && (i : k : l))` implies `j == k`. The
  converse is not a theorem (`M5_iff_is_false` gives a counterexample: `j = k = [0,1]`, `i = [5,6]`, `l = [7,8]`).
  `AxiomSpec` first tested it as a biconditional, which passed only because its generator never produced `j == k`;
  since #339 it tests the implication.
- **M3 and M4 need unbounded endpoints.** They are proved for `Int` as a mathematical type. M3 and the existential
  M4 build periods at `lo - 1` and `hi + 1`, so they cannot hold at the very edge of a bounded endpoint type: not
  for `Instant`, and not for Scala `Int` or `Long` either. `AxiomSpec`'s generator avoids those intervals. The
  universal theorems (M1, M2, M5, ML1-ML3, `M4_all`, `M4_1`) carry over to any subrange of the integers.
- **Apalache's M4.1 is the `M4` check.** It uses the witness `[m.hi, n.lo]` and does not model `union`; the Lean
  `M4_1` is the one that talks about `union`.
- **No moments or points.** The library only has intervals with `lo < hi`, and `AxiomSpec` only covers the `Meets`
  axioms, so the moment and point axioms of the paper are not modeled.

## Differential check: tying the model to the Scala code

The relation and operation definitions in the specs are copies of `Interval.scala`. To catch transcription
mistakes, `src/test/scala/.../DifferentialSpec.scala` runs the **real library** on all 100 pairs of intervals
with endpoints in 0..4 and 70 (interval, point) cases, covering every public method and alias (`endedBy`,
`precededBy`, ...), `findRelation`, `Relation.apply`/`inverse`, `Relation.full/dur/con/concur` and all 169
entries of the real `transitivityTable`, and `Relation.constraints` on all 484 pairs of 22 relations (the
empty relation, every basic relation, `full`/`dur`/`con`/`concur` and four mixed sets). It renders the results as
`lean/Between/Golden.lean`.
`lean/Between/Differential.lean` then evaluates the Lean model on the same inputs, and the kernel checks
that every value is identical (`pairs_match`, `points_match`, `inverse_match`, `sets_match`, `table_match`, `constraints_match`). The last one compares `Relation.constraints`
with `comp` in `Algebra.lean` on those 22 x 22 sets. That is a check on a grid, not a proof that the two agree on all
sets, but the grid separates the plausible mistakes (swapped arguments, intersection for union, a wrong empty set).

- `sbt test` fails if `Golden.lean` is stale. After changing `Interval.scala` or `Relation.scala`, regenerate
  with `UPDATE_GOLDEN=1 sbt test`, then run `lake build`: a behavior change that the model does not follow
  makes the Lean build fail.
- Only the Lean model is checked against the Scala code. The Apalache specs are hand-copied from `Interval.scala`
  and checked by reading, and `Allen.tla`, `AllenOps.tla`, `AllenPoints.tla` and `AllenAxioms.tla` are not tied to the
  library by a test. In `AllenPoints.tla` the two points are `c1 < c2` (from `Allen.Init`), so the Apalache
  `PointPos` and `ClampOk` checks only exercise the case `p < q`; Lean's `clamp_nearest` and `point_trichotomy` cover
  every point.
- `gen.py` also parses `full` and `concur` from `Relation.scala`, so the transitivity table and the Lean and
  Apalache specs are regenerated from the source and not from a hand copy.

## Other endpoint types

The proofs are about `T = Int`. `src/test/.../OrderIsomorphismSpec.scala` extends them to other types: for each
ordering it checks that `Interval[T]` returns exactly what `Interval[Int]` returns once every endpoint is replaced by
its rank in the ordering, for every method and alias. It covers `Double` (the default total ordering, where
`-0.0 < 0.0` and `NaN` is largest, and the IEEE ordering), `Float`, `java.math.BigDecimal` (equal values at
different scales), Scala `BigDecimal` and `String`. Because the `Int` behavior is what the Lean model reproduces
(`Golden.lean`), this transfers the guarantees to those types on the tested grid. This test found a real bug: the
code compared some endpoints with `==` instead of the `Ordering`, which broke the relation algebra for `Double`,
`Float` and `java.math.BigDecimal` (fixed in #337).

## Scope

Results are proven for `T = Int`. For other endpoint types they rest on `OrderIsomorphismSpec`, a finite test, and
not on a proof; a type with an `Ordering` that is not a total preorder is not covered. Both the differential check
and the order-isomorphism test compare on a finite grid (endpoints 0..4 for `Int`). The grid covers every ordering
pattern of the endpoints of two intervals, and of an interval and a point. That is enough for the current code,
because the methods only compare endpoints (no arithmetic), so their result depends only on the ordering pattern.
It would not be enough for code that did arithmetic on endpoints (such as `p + 1`) or relied on overflow, where
Lean's unbounded `Int` and a fixed-width Scala `Int` differ. The grid is a finite check, not a proof of equivalence.
`Relation.constraints` is compared with `comp` only on the 22 x 22 sets of `DifferentialSpec`.
Tightness (`table_tight`, `comp_tight`) means that every listed relation is realized by some triple of intervals.
Over `Int` it does not mean that every pair `t`, `v` with `r(t, v)` has an intermediate `u`: for `t = [1,2]` and
`v = [0,3]` we have `t d v` but no integer interval `u` with `t d u` and `u d v`. Arguments that need such a `u`
assume a dense order. `Interval`'s own case-class `==` and `hashCode` use `==` on the endpoints, so two intervals with
a `NaN` endpoint, or with `java.math.BigDecimal` endpoints `1.0` and `1.00`, are not `==` although `is` holds; the
relation methods are not affected. The specs model the Scala code, they do not execute it. `Option` results are modeled as 0/1-element
sets in Apalache and `Option` in Lean. `Set[Interval]` from `minus` is a `List` in Lean and a set of tuples in
Apalache. Not modeled: `toString`.
