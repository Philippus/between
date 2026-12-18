import Between.OpsProofs

/-! The `Meets` axioms of Allen and Hayes, "Moments and Points in an Interval-Based Temporal Logic",
as tested in `AxiomSpec.scala` (labels M1-M5, ML1-ML3, M4.1). `Meets` is the library's `m` relation. -/

namespace Between
namespace Iv

/-- `i.meets(j)`: the end of `i` is the start of `j`. -/
def Meets (t s : Iv) : Prop := Rel.m.holds t s

theorem meets_iff (t s : Iv) : Meets t s ↔ t.hi = s.lo := Iff.rfl

/-- `i : m : l` -- some period lies between the end of `i` and the start of `l`. -/
def Separated (i l : Iv) : Prop := ∃ m, Meets i m ∧ Meets m l

theorem separated_iff (i l : Iv) : Separated i l ↔ i.hi < l.lo := by
  constructor
  · rintro ⟨m, h1, h2⟩; have := m.h; simp only [meets_iff] at h1 h2; omega
  · intro h; exact ⟨⟨i.hi, l.lo, h⟩, rfl, rfl⟩

theorem ext (a b : Iv) (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) : a = b := by
  obtain ⟨a1, a2, ha⟩ := a; obtain ⟨b1, b2, hb⟩ := b
  simp only at h1 h2; subst h1; subst h2; rfl

/-- M1: if two periods both meet a third, then any period met by one must also be met by the other. -/
theorem M1 (i j k l : Iv) : Meets i j → Meets i k → Meets l j → Meets l k := by
  simp only [meets_iff]; omega

/-- M2: if `i` meets `j` and `k` meets `l`, then exactly one of: `i` meets `l`; there is an `m` with
`i : m : l`; there is an `n` with `k : n : j`. -/
theorem M2 (i j k l : Iv) (h1 : Meets i j) (h2 : Meets k l) :
    (Meets i l ∧ ¬ Separated i l ∧ ¬ Separated k j) ∨
    (¬ Meets i l ∧ Separated i l ∧ ¬ Separated k j) ∨
    (¬ Meets i l ∧ ¬ Separated i l ∧ Separated k j) := by
  simp only [meets_iff, separated_iff] at *; omega

/-- ML1: an interval cannot meet itself. -/
theorem ML1 (i : Iv) : ¬ Meets i i := by
  have := i.h; simp only [meets_iff]; omega

/-- ML2: if `i` meets `j` then `j` does not meet `i`. -/
theorem ML2 (i j : Iv) : Meets i j → ¬ Meets j i := by
  have := i.h; have := j.h; simp only [meets_iff]; omega

/-- ML3: there is no period `m` such that `i : m : i`. -/
theorem ML3 (i : Iv) : ¬ ∃ m, Meets i m ∧ Meets m i := by
  rintro ⟨m, h1, h2⟩; have := i.h; have := m.h; simp only [meets_iff] at h1 h2; omega

/-- M3: time does not start or stop. (Holds because endpoints are unbounded; a bounded endpoint type
has no period before an interval that starts at its minimum.) -/
theorem M3 (i : Iv) : ∃ j k, Meets j i ∧ Meets i k :=
  ⟨⟨i.lo - 1, i.lo, by omega⟩, ⟨i.hi, i.hi + 1, by omega⟩, rfl, rfl⟩

/-- M4 (Allen): if `i` meets `j`, there are `m, n` around them and a `k` with `m : k : n`. -/
theorem M4 (i j : Iv) (h : Meets i j) : ∃ k m n, Meets m i ∧ Meets j n ∧ Meets m k ∧ Meets k n := by
  have := i.h; have := j.h; simp only [meets_iff] at h
  exact ⟨⟨i.lo, j.hi, by omega⟩, ⟨i.lo - 1, i.lo, by omega⟩, ⟨j.hi, j.hi + 1, by omega⟩,
    rfl, rfl, rfl, rfl⟩

/-- M4, as `AxiomSpec` tests it: for any `m, n` around two meeting periods, the span between `m` and
`n` is a period `k` with `m : k : n`. -/
theorem M4_all (i j m n : Iv) (h : Meets i j) (hm : Meets m i) (hn : Meets j n) :
    ∃ k, Meets m k ∧ Meets k n := by
  have := i.h; have := j.h; simp only [meets_iff] at *
  exact ⟨⟨m.hi, n.lo, by omega⟩, rfl, rfl⟩

/-- M4.1: if `i` meets `j`, their union `i + j` exists, and sits between any `m` and `n` around them. -/
theorem M4_1 (i j : Iv) (h : Meets i j) :
    ∃ u, i.union j = some u ∧ ∀ m n, Meets m i → Meets j n → Meets m u ∧ Meets u n := by
  have h1 := i.h; have h2 := j.h; simp only [meets_iff] at h
  obtain ⟨u, hu⟩ := (union_some_iff i j).mpr (by omega)
  refine ⟨u, hu, fun m n hm hn => ?_⟩
  have := union_eq_span i j u hu; subst this
  simp only [meets_iff, span] at *; omega

/-- M5: there is only one time period between any two meeting places. -/
theorem M5 (i j k l : Iv) (h1 : Meets i j) (h2 : Meets j l) (h3 : Meets i k) (h4 : Meets k l) :
    j = k := by
  have := j.h; have := k.h; simp only [meets_iff] at *
  exact ext j k (by omega) (by omega)

/-- M5 is an implication, not a biconditional:
`((i meets j && j meets l) && (i meets k && k meets l)) == (j == k)` is not a theorem. The converse
direction (`j == k` implies the meets) fails, e.g. `j = k = [0,1]`, `i = [5,6]`, `l = [7,8]`.
(`AxiomSpec` tested the biconditional until #339.) -/
theorem M5_iff_is_false :
    ¬ ∀ i j k l : Iv, ((Meets i j ∧ Meets j l) ∧ (Meets i k ∧ Meets k l)) ↔ j = k := by
  intro h
  have := (h ⟨5, 6, by decide⟩ ⟨0, 1, by decide⟩ ⟨0, 1, by decide⟩ ⟨7, 8, by decide⟩).mpr rfl
  simp only [Meets, Rel.holds, rM] at this
  omega

end Iv
end Between
