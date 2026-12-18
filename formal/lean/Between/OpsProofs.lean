import Between.Ops

namespace Between
namespace Iv

open Classical

/-! Endpoint characterizations of the Scala predicates. -/

theorem enclosedBy_iff (t s : Iv) : t.enclosedBy s ↔ s.lo ≤ t.lo ∧ t.hi ≤ s.hi := by
  obtain ⟨a, b, h1⟩ := t; obtain ⟨c, e, h2⟩ := s
  simp only [enclosedBy, Rel.holds, rD, rS, rF]; omega

theorem abuts_iff (t s : Iv) : t.abuts s ↔ t.hi = s.lo ∨ s.hi = t.lo := by
  simp only [abuts, Rel.holds, rM] <;> omega

theorem lt_iff (t s : Iv) : Rel.lt.holds t s ↔ t.hi < s.lo := Iff.rfl
theorem gt_iff (t s : Iv) : Rel.gt.holds t s ↔ s.hi < t.lo := Iff.rfl

theorem mk?_eq_some {lo hi : Int} {i : Iv} (h : mk? lo hi = some i) : i.lo = lo ∧ i.hi = hi := by
  unfold mk? at h; split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem mk?_isSome {lo hi : Int} (h : lo < hi) : ∃ i, mk? lo hi = some i := by
  unfold mk?; simp [h]

theorem mk?_none {lo hi : Int} (h : mk? lo hi = none) : ¬ lo < hi := by
  unfold mk? at h; split at h <;> simp_all

/-! ## span -/

/-- `span` is the least interval enclosing both arguments. -/
theorem span_least (t s x : Iv) :
    (t.lo ≥ x.lo ∧ t.hi ≤ x.hi) → (s.lo ≥ x.lo ∧ s.hi ≤ x.hi) →
    ((span t s).lo ≥ x.lo ∧ (span t s).hi ≤ x.hi) := by
  intro h1 h2; simp only [span]; omega

theorem span_encloses (t s : Iv) :
    t.enclosedBy (span t s) ∧ s.enclosedBy (span t s) := by
  simp only [enclosedBy_iff, span]; omega

/-! ## gap -/

theorem gap_some_iff (t s : Iv) : (∃ g, t.gap s = some g) ↔ (t.hi < s.lo ∨ s.hi < t.lo) := by
  unfold gap; simp only [lt_iff, gt_iff]
  constructor
  · rintro ⟨g, hg⟩; split at hg
    · assumption
    · cases hg
  · intro h; have h' := t.h; have h'' := s.h
    rw [if_pos h]; exact mk?_isSome (by omega)

/-- The gap is exactly the stretch between the two intervals; it meets both. -/
theorem gap_spec (t s g : Iv) (h : t.gap s = some g) :
    (t.hi < s.lo → g.lo = t.hi ∧ g.hi = s.lo) ∧ (s.hi < t.lo → g.lo = s.hi ∧ g.hi = t.lo) ∧
    g.abuts t ∧ g.abuts s := by
  unfold gap at h; split at h
  · obtain ⟨h1, h2⟩ := mk?_eq_some h
    have := t.h; have := s.h
    simp only [lt_iff, gt_iff] at *
    simp only [abuts_iff]; omega
  · cases h

/-! ## intersection -/

theorem intersection_some_iff (t s : Iv) :
    (∃ i, t.intersection s = some i) ↔ (∃ x : Iv, x.enclosedBy t ∧ x.enclosedBy s) := by
  unfold intersection
  simp only [lt_iff, gt_iff, abuts_iff, enclosedBy_iff]
  constructor
  · rintro ⟨i, hi⟩; split at hi
    · obtain ⟨h1, h2⟩ := mk?_eq_some hi
      have := i.h; exact ⟨i, by omega⟩
    · cases hi
  · rintro ⟨x, hx1, hx2⟩; have := x.h; have := t.h; have := s.h
    rw [if_pos (by omega)]; exact mk?_isSome (by omega)

/-- `intersection` is the greatest common sub-interval. -/
theorem intersection_greatest (t s i x : Iv) (h : t.intersection s = some i)
    (hx1 : x.enclosedBy t) (hx2 : x.enclosedBy s) : x.enclosedBy i := by
  unfold intersection at h; split at h
  · obtain ⟨h1, h2⟩ := mk?_eq_some h
    simp only [enclosedBy_iff] at *; omega
  · cases h

theorem intersection_encloses (t s i : Iv) (h : t.intersection s = some i) :
    i.enclosedBy t ∧ i.enclosedBy s := by
  unfold intersection at h; split at h
  · obtain ⟨h1, h2⟩ := mk?_eq_some h
    simp only [enclosedBy_iff]; omega
  · cases h

/-! ## union -/

theorem union_some_iff (t s : Iv) : (∃ u, t.union s = some u) ↔ ¬(t.hi < s.lo ∨ s.hi < t.lo) := by
  unfold union; simp only [lt_iff, gt_iff]
  constructor
  · rintro ⟨u, hu⟩; split at hu
    · assumption
    · cases hu
  · intro h; have := t.h; have := s.h
    rw [if_pos h]; exact mk?_isSome (by omega)

/-- When it exists, `union` is the span. -/
theorem union_eq_span (t s u : Iv) (h : t.union s = some u) : u = span t s := by
  unfold union at h; split at h
  · obtain ⟨h1, h2⟩ := mk?_eq_some h
    obtain ⟨a, b, hu⟩ := u; simp only [span] at *; simp_all
  · cases h

/-! ## chop -/

theorem chop_some_iff (t : Iv) (p : Int) : (∃ r, t.chop p = some r) ↔ t.lo < p ∧ p < t.hi := by
  unfold chop; split <;> simp_all

theorem chop_spec (t : Iv) (p : Int) (l r : Iv) (h : t.chop p = some (l, r)) :
    l.lo = t.lo ∧ l.hi = p ∧ r.lo = p ∧ r.hi = t.hi ∧ Rel.m.holds l r := by
  unfold chop at h; split at h
  · cases h; simp [Rel.holds, rM]
  · cases h

/-! ## minus -/

/-- The pieces of `minus`, as endpoint pairs. -/
theorem minus_ends (t s : Iv) : (t.minus s).map (fun i => (i.lo, i.hi)) =
    if t.enclosedBy s then []
    else if Rel.o.holds t s ∨ Rel.fi.holds t s then [(t.lo, s.lo)]
    else if Rel.oi.holds t s ∨ Rel.si.holds t s then [(s.hi, t.hi)]
    else if Rel.di.holds t s then [(t.lo, s.lo), (s.hi, t.hi)]
    else [(t.lo, t.hi)] := by
  by_cases h1 : t.enclosedBy s
  · simp [minus, h1]
  by_cases h2 : Rel.o.holds t s ∨ Rel.fi.holds t s
  · simp [minus, h1, h2]
  by_cases h3 : Rel.oi.holds t s ∨ Rel.si.holds t s
  · simp [minus, h1, h2, h3]
  by_cases h4 : Rel.di.holds t s
  · simp [minus, h1, h2, h3, h4]
  · simp [minus, h1, h2, h3, h4]

/-- Endpoint view of the case analysis in `minus`. -/
theorem minus_cases (t s : Iv) (p : Iv) (hp : p ∈ t.minus s) :
    (¬ t.enclosedBy s) ∧ ((p.lo = t.lo ∧ p.hi = s.lo ∧ t.lo < s.lo ∧ s.lo < t.hi ∧ s.hi ≥ t.hi) ∨
      (p.lo = s.hi ∧ p.hi = t.hi ∧ t.hi > s.hi ∧ s.hi > t.lo ∧ s.lo ≤ t.lo) ∨
      (p.lo = t.lo ∧ p.hi = s.lo ∧ t.lo < s.lo ∧ s.hi < t.hi) ∨
      (p.lo = s.hi ∧ p.hi = t.hi ∧ t.lo < s.lo ∧ s.hi < t.hi) ∨
      (p.lo = t.lo ∧ p.hi = t.hi ∧ (t.hi ≤ s.lo ∨ s.hi ≤ t.lo))) := by
  have h : (p.lo, p.hi) ∈ (t.minus s).map (fun i : Iv => (i.lo, i.hi)) := List.mem_map_of_mem hp
  rw [minus_ends] at h
  have := t.h; have := s.h
  simp only [enclosedBy_iff, Rel.holds, rO, rF, rS, rD, rM, rLt] at *
  split at h
  · simp at h
  split at h
  · simp at h; omega
  split at h
  · simp at h; omega
  split at h
  · simp at h; omega
  · simp at h; omega

/-- Every piece of `t minus s` lies inside `t`. -/
theorem minus_enclosed (t s p : Iv) (hp : p ∈ t.minus s) : p.enclosedBy t := by
  have := minus_cases t s p hp
  have := t.h; have := s.h
  rw [enclosedBy_iff]; omega

/-- Every piece of `t minus s` is disjoint from `s` (relation in {<, m, mi, >}). -/
theorem minus_disjoint (t s p : Iv) (hp : p ∈ t.minus s) : p.hi ≤ s.lo ∨ s.hi ≤ p.lo := by
  have := minus_cases t s p hp
  have := t.h; have := s.h; omega

/-- The pieces of `t minus s` are pairwise disjoint. -/
theorem minus_pairwise (t s : Iv) :
    (t.minus s).Pairwise (fun p q => p.hi ≤ q.lo ∨ q.hi ≤ p.lo) := by
  have h : ((t.minus s).map (fun i : Iv => (i.lo, i.hi))).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1) := by
    rw [minus_ends]
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · rename_i h; simp only [Rel.holds, rD] at h; have := s.h; simp; omega
    · simp
  exact List.pairwise_map.mp h

/-- `t minus s` covers everything in `t` that avoids `s`: the pieces are maximal. -/
theorem minus_covers (t s x : Iv) (hx : x.enclosedBy t) (hd : x.hi ≤ s.lo ∨ s.hi ≤ x.lo) :
    ∃ p ∈ t.minus s, x.enclosedBy p := by
  rw [enclosedBy_iff] at hx
  have := t.h; have := s.h; have := x.h
  by_cases h1 : t.enclosedBy s
  · exfalso; rw [enclosedBy_iff] at h1; omega
  by_cases h2 : Rel.o.holds t s ∨ Rel.fi.holds t s
  · have h2' := h2
    simp only [Rel.holds, rO, rF] at h2'
    refine ⟨⟨t.lo, s.lo, by omega⟩, ?_, ?_⟩
    · simp only [minus, dif_neg h1, dif_pos h2]; exact List.mem_singleton_self _
    · rw [enclosedBy_iff]; dsimp only; omega
  by_cases h3 : Rel.oi.holds t s ∨ Rel.si.holds t s
  · have h3' := h3
    simp only [Rel.holds, rO, rS] at h3'
    refine ⟨⟨s.hi, t.hi, by omega⟩, ?_, ?_⟩
    · simp only [minus, dif_neg h1, dif_neg h2, dif_pos h3]; exact List.mem_singleton_self _
    · rw [enclosedBy_iff]; dsimp only; omega
  by_cases h4 : Rel.di.holds t s
  · have h4' := h4
    simp only [Rel.holds, rD] at h4'
    simp only [minus, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
    rcases hd with h | h
    · exact ⟨⟨t.lo, s.lo, by omega⟩, List.mem_cons_self .., by
        rw [enclosedBy_iff]; dsimp only; omega⟩
    · exact ⟨⟨s.hi, t.hi, by omega⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
        rw [enclosedBy_iff]; dsimp only; omega⟩
  · have h2' := h2; have h3' := h3; have h4' := h4
    simp only [Rel.holds, rO, rF, rS, rD] at h2' h3' h4'
    simp only [minus, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
    refine ⟨t, List.mem_singleton_self _, ?_⟩
    rw [enclosedBy_iff]; omega

/-- `t minus s` is empty exactly when `t` is enclosed by `s`. -/
theorem minus_nil_iff (t s : Iv) : t.minus s = [] ↔ t.enclosedBy s := by
  constructor
  · intro h; refine Classical.byContradiction fun hn => ?_
    have := minus_ends t s
    rw [h, if_neg hn] at this
    simp only [List.map_nil] at this
    split at this
    · simp at this
    split at this
    · simp at this
    split at this
    · simp at this
    · simp at this
  · intro h; simp [minus, h]

/-! ## Point operations -/

theorem encloses_iff (t s : Iv) : t.encloses s ↔ s.enclosedBy t := by
  obtain ⟨a, b, h1⟩ := t; obtain ⟨c, e, h2⟩ := s
  simp only [encloses, enclosedBy_iff, Rel.holds, rD, rS, rF]; omega

/-- A point is before, in, or after an interval, and exactly one of the three. -/
theorem point_trichotomy (t : Iv) (p : Int) :
    (t.beforePt p ∧ ¬ t.containsPt p ∧ ¬ t.afterPt p) ∨
    (¬ t.beforePt p ∧ t.containsPt p ∧ ¬ t.afterPt p) ∨
    (¬ t.beforePt p ∧ ¬ t.containsPt p ∧ t.afterPt p) := by
  have := t.h; simp only [beforePt, containsPt, afterPt]; omega

/-- `after(p)`: every point of the interval is greater than `p`. -/
theorem afterPt_iff (t : Iv) (p : Int) : t.afterPt p ↔ ∀ q, t.containsPt q → p < q := by
  have := t.h; simp only [afterPt, containsPt]
  constructor
  · intro h q hq; omega
  · intro h; exact h t.lo ⟨Int.le_refl _, by omega⟩

/-- `before(p)`: every point of the interval is less than `p`. -/
theorem beforePt_iff (t : Iv) (p : Int) : t.beforePt p ↔ ∀ q, t.containsPt q → q < p := by
  have := t.h; simp only [beforePt, containsPt]
  constructor
  · intro h q hq; omega
  · intro h; exact h t.hi ⟨by omega, Int.le_refl _⟩

theorem withMinus_some_iff (t : Iv) (p : Int) : (∃ r, t.withMinus p = some r) ↔ p < t.hi := by
  unfold withMinus; constructor
  · rintro ⟨r, hr⟩; have := mk?_eq_some hr; have := r.h; omega
  · intro h; exact mk?_isSome h

theorem withPlus_some_iff (t : Iv) (p : Int) : (∃ r, t.withPlus p = some r) ↔ t.lo < p := by
  unfold withPlus; constructor
  · rintro ⟨r, hr⟩; have := mk?_eq_some hr; have := r.h; omega
  · intro h; exact mk?_isSome h

theorem withMinus_spec (t r : Iv) (p : Int) (h : t.withMinus p = some r) :
    r.lo = p ∧ r.hi = t.hi := mk?_eq_some h

theorem withPlus_spec (t r : Iv) (p : Int) (h : t.withPlus p = some r) :
    r.lo = t.lo ∧ r.hi = p := mk?_eq_some h

/-- Replacing an endpoint by itself is the identity. -/
theorem withMinus_self (t : Iv) : t.withMinus t.lo = some t := by
  unfold withMinus mk?; simp [t.h]

theorem withPlus_self (t : Iv) : t.withPlus t.hi = some t := by
  unfold withPlus mk?; simp [t.h]

/-- `clamp` is `max lo (min p hi)`. -/
theorem clamp_eq (t : Iv) (p : Int) : t.clamp p = max t.lo (min p t.hi) := by
  have := t.h; unfold clamp
  split
  · omega
  · split <;> omega

/-- `clamp` lands in the interval and is the identity exactly on its points. -/
theorem clamp_contains (t : Iv) (p : Int) : t.containsPt (t.clamp p) := by
  have := t.h; rw [clamp_eq]; simp only [containsPt]; omega

theorem clamp_eq_iff (t : Iv) (p : Int) : t.clamp p = p ↔ t.containsPt p := by
  have := t.h; rw [clamp_eq]; simp only [containsPt]; omega

theorem clamp_idem (t : Iv) (p : Int) : t.clamp (t.clamp p) = t.clamp p :=
  (clamp_eq_iff t _).mpr (clamp_contains t p)

theorem clamp_mono (t : Iv) (p q : Int) (h : p ≤ q) : t.clamp p ≤ t.clamp q := by
  have := t.h; rw [clamp_eq, clamp_eq]; omega

/-- `clamp p` is a nearest point of the interval to `p`. -/
theorem clamp_nearest (t : Iv) (p q : Int) (hq : t.containsPt q) :
    ((t.clamp p) - p).natAbs ≤ (q - p).natAbs := by
  have := t.h; rw [clamp_eq]; simp only [containsPt] at hq; omega

end Iv
end Between
