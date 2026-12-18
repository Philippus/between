import Between.Defs
import Between.Table

namespace Between

open Rel

/-- Closes goals whose hypotheses (after unfolding) are contradictory or trivially true over `Int`. -/
local macro "arith" : tactic =>
  `(tactic| (simp only [Rel.holds, rLt, rM, rO, rS, rD, rF] at * <;> omega))

/-- 1a. At most one relation holds. -/
theorem unique (t u : Iv) (r q : Rel) (hr : r.holds t u) (hq : q.holds t u) : r = q := by
  obtain ⟨a, b, h1⟩ := t; obtain ⟨c, e, h2⟩ := u
  cases r <;> cases q <;> first | rfl | (exfalso; arith)

/-- 1b. At least one relation holds: `findRelation`'s `.get` never fails. -/
theorem exists_rel (t u : Iv) : ∃ r : Rel, r.holds t u := by
  obtain ⟨a, b, h1⟩ := t; obtain ⟨c, e, h2⟩ := u
  rcases Int.lt_trichotomy a c with h | h | h <;> rcases Int.lt_trichotomy b e with h' | h' | h' <;>
  rcases Int.lt_trichotomy b c with h'' | h'' | h'' <;> rcases Int.lt_trichotomy a e with h''' | h''' | h''' <;>
  first
  | (refine ⟨.lt, ?_⟩; arith) | (refine ⟨.m, ?_⟩; arith) | (refine ⟨.o, ?_⟩; arith) | (refine ⟨.fi, ?_⟩; arith)
  | (refine ⟨.di, ?_⟩; arith) | (refine ⟨.s, ?_⟩; arith) | (refine ⟨.eq, ?_⟩; arith) | (refine ⟨.si, ?_⟩; arith)
  | (refine ⟨.d, ?_⟩; arith) | (refine ⟨.f, ?_⟩; arith) | (refine ⟨.oi, ?_⟩; arith) | (refine ⟨.mi, ?_⟩; arith)
  | (refine ⟨.gt, ?_⟩; arith)
  | (exfalso; omega)

theorem exactly_one (t u : Iv) : ∃ r : Rel, r.holds t u ∧ ∀ q : Rel, q.holds t u → q = r :=
  let ⟨r, hr⟩ := exists_rel t u
  ⟨r, hr, fun q hq => unique t u q r hq hr⟩

/-- 2a. `inverse` really is the converse relation. -/
theorem inverse_holds (r : Rel) (t u : Iv) : r.inverse.holds u t ↔ r.holds t u := by
  obtain ⟨a, b, h1⟩ := t; obtain ⟨c, e, h2⟩ := u
  cases r <;> simp only [Rel.inverse, Rel.holds, rLt, rM, rO, rS, rD, rF] <;> omega

/-- 2b. `inverse` is an involution. -/
theorem inverse_inverse (r : Rel) : r.inverse.inverse = r := by cases r <;> rfl

set_option maxHeartbeats 4000000 in
/-- 3a. Soundness of `transitivityTable` for every integer-endpoint triple of intervals:
the actual relation between `t` and `v` is always in the table entry. -/
theorem table_sound (r1 r2 r : Rel) (t u v : Iv)
    (h1 : r1.holds t u) (h2 : r2.holds u v) (h3 : r.holds t v) : r ∈ table r1 r2 := by
  obtain ⟨a, b, h1'⟩ := t; obtain ⟨c, e, h2'⟩ := u; obtain ⟨g, k, h3'⟩ := v
  cases r1 <;> cases r2 <;> cases r <;> first | decide | (exfalso; arith)

/-- The decidable mirror agrees with `Rel.holds`. -/
theorem holdsB_iff (r : Rel) (a b c e : Int) (h1 : a < b) (h2 : c < e) :
    r.holdsB a b c e = true ↔ r.holds ⟨a, b, h1⟩ ⟨c, e, h2⟩ := by
  cases r <;> simp only [Rel.holdsB, Rel.holds, rLt, rM, rO, rS, rD, rF, decide_eq_true_eq] <;> omega

/-- Every concrete witness in the generated list is valid (checked by the kernel). -/
theorem witnesses_ok : witnesses.all W.ok = true := by decide +kernel

/-- Every (r1, r2, r) in the table is claimed by some witness (checked by the kernel). -/
theorem table_covered :
    ∀ r1 ∈ Rel.all, ∀ r2 ∈ Rel.all, ∀ r ∈ table r1 r2,
      witnesses.any (fun w => decide (w.r1 = r1 ∧ w.r2 = r2 ∧ w.r = r)) = true := by
  decide +kernel

/-- 3b. The table is tight: every relation it lists is realized by some triple of intervals. -/
theorem table_tight (r1 r2 r : Rel) (hr : r ∈ table r1 r2) :
    ∃ t u v : Iv, r1.holds t u ∧ r2.holds u v ∧ r.holds t v := by
  have := table_covered r1 r1.mem_all r2 r2.mem_all r hr
  obtain ⟨w, hw, hmatch⟩ := List.any_eq_true.mp this
  have hok := List.all_eq_true.mp witnesses_ok w hw
  obtain ⟨e1, e2, e3⟩ := of_decide_eq_true hmatch
  subst e1 e2 e3
  simp only [W.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩ := hok
  exact ⟨⟨w.a1, w.a2, ha⟩, ⟨w.b1, w.b2, hb⟩, ⟨w.c1, w.c2, hc⟩,
    (holdsB_iff _ _ _ _ _ ha hb).mp h1, (holdsB_iff _ _ _ _ _ hb hc).mp h2,
    (holdsB_iff _ _ _ _ _ ha hc).mp h3⟩

end Between
