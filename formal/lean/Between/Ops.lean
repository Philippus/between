import Between.Defs

namespace Between

open Classical

/-- `Interval.apply`: the smart constructor. -/
noncomputable def mk? (lo hi : Int) : Option Iv :=
  if h : lo < hi then some ⟨lo, hi, h⟩ else none

namespace Iv

def abuts (t s : Iv) : Prop := Rel.m.holds t s ∨ Rel.mi.holds t s
def enclosedBy (t s : Iv) : Prop :=
  Rel.d.holds t s ∨ Rel.eq.holds t s ∨ Rel.s.holds t s ∨ Rel.f.holds t s

/-- `gap` -/
noncomputable def gap (t s : Iv) : Option Iv :=
  if Rel.lt.holds t s ∨ Rel.gt.holds t s then mk? (min t.hi s.hi) (max t.lo s.lo) else none

/-- `intersection` -/
noncomputable def intersection (t s : Iv) : Option Iv :=
  if ¬(Rel.lt.holds t s ∨ t.abuts s ∨ Rel.gt.holds t s) then mk? (max t.lo s.lo) (min t.hi s.hi)
  else none

/-- `span` (uses the unchecked constructor, so validity is a proof obligation here). -/
def span (t s : Iv) : Iv :=
  ⟨min t.lo s.lo, max t.hi s.hi, by have := t.h; have := s.h; omega⟩

/-- `union` -/
noncomputable def union (t s : Iv) : Option Iv :=
  if ¬(Rel.lt.holds t s ∨ Rel.gt.holds t s) then mk? (min t.lo s.lo) (max t.hi s.hi) else none

/-- `minus`, as a list standing in for Scala's `Set`. Every `new Interval(..)` in the Scala code
bypasses the smart constructor, so each piece carries a proof that `lo < hi`. -/
noncomputable def minus (t s : Iv) : List Iv :=
  if _ : t.enclosedBy s then []
  else if h : Rel.o.holds t s ∨ Rel.fi.holds t s then
    [⟨t.lo, s.lo, by have := t.h; have := s.h; simp only [Rel.holds, rO, rF] at h; omega⟩]
  else if h : Rel.oi.holds t s ∨ Rel.si.holds t s then
    [⟨s.hi, t.hi, by have := t.h; have := s.h; simp only [Rel.holds, rO, rS] at h; omega⟩]
  else if h : Rel.di.holds t s then
    [⟨t.lo, s.lo, by have := t.h; have := s.h; simp only [Rel.holds, rD] at h; omega⟩,
     ⟨s.hi, t.hi, by have := t.h; have := s.h; simp only [Rel.holds, rD] at h; omega⟩]
  else [t]

/-- `chop` -/
noncomputable def chop (t : Iv) (p : Int) : Option (Iv × Iv) :=
  if h : t.lo < p ∧ t.hi > p then some (⟨t.lo, p, h.1⟩, ⟨p, t.hi, h.2⟩) else none

/-! Point operations. -/

def encloses (t s : Iv) : Prop :=
  Rel.di.holds t s ∨ Rel.eq.holds t s ∨ Rel.si.holds t s ∨ Rel.fi.holds t s

/-- `after(p)` -/
def afterPt (t : Iv) (p : Int) : Prop := p < t.lo
/-- `before(p)` -/
def beforePt (t : Iv) (p : Int) : Prop := t.hi < p
/-- `contains(p)` -/
def containsPt (t : Iv) (p : Int) : Prop := t.lo ≤ p ∧ t.hi ≥ p

/-- `with-` -/
noncomputable def withMinus (t : Iv) (p : Int) : Option Iv := mk? p t.hi
/-- `with+` -/
noncomputable def withPlus (t : Iv) (p : Int) : Option Iv := mk? t.lo p

/-- `clamp` -/
def clamp (t : Iv) (p : Int) : Int :=
  if p < t.lo then t.lo else if p > t.hi then t.hi else p

end Iv
end Between
