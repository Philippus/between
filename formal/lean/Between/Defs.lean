namespace Between

/-- Mirrors `Interval[T]` over `T = Int`: the smart constructor guarantees `lo < hi`. -/
structure Iv where
  lo : Int
  hi : Int
  h  : lo < hi

inductive Rel
  | lt | m | o | fi | di | s | eq | si | d | f | oi | mi | gt
  deriving DecidableEq, Repr

def Rel.all : List Rel := [.lt, .m, .o, .fi, .di, .s, .eq, .si, .d, .f, .oi, .mi, .gt]

theorem Rel.mem_all (r : Rel) : r ∈ Rel.all := by cases r <;> simp [Rel.all]

/-- `Relation.inverse` in Relation.scala -/
def Rel.inverse : Rel → Rel
  | .lt => .gt | .gt => .lt | .m => .mi | .mi => .m | .o => .oi | .oi => .o
  | .fi => .f  | .f => .fi  | .di => .d | .d => .di | .s => .si | .si => .s
  | .eq => .eq

/-! Base relations exactly as in Interval.scala (`t` is `this`, `s` the argument). -/
def rLt (t s : Iv) : Prop := t.hi < s.lo
def rM (t s : Iv) : Prop := t.hi = s.lo
def rO (t s : Iv) : Prop := t.lo < s.lo ∧ t.hi > s.lo ∧ t.hi < s.hi
def rS (t s : Iv) : Prop := t.lo = s.lo ∧ t.hi < s.hi
def rD (t s : Iv) : Prop := t.lo > s.lo ∧ t.hi < s.hi
def rF (t s : Iv) : Prop := t.lo > s.lo ∧ t.hi = s.hi

/-- `Relation.apply` -/
def Rel.holds : Rel → Iv → Iv → Prop
  | .lt, t, u => rLt t u
  | .m,  t, u => rM t u
  | .o,  t, u => rO t u
  | .fi, t, u => rF u t
  | .di, t, u => rD u t
  | .s,  t, u => rS t u
  | .eq, t, u => t.lo = u.lo ∧ t.hi = u.hi   -- `sameAs` (ordering.equiv)
  | .si, t, u => rS u t
  | .d,  t, u => rD t u
  | .f,  t, u => rF t u
  | .oi, t, u => rO u t
  | .mi, t, u => rM u t
  | .gt, t, u => rLt u t

/-- Decidable mirror of `Rel.holds` on raw endpoints, used to check concrete witnesses. -/
def Rel.holdsB : Rel → Int → Int → Int → Int → Bool
  | .lt, _, b, c, _ => decide (b < c)
  | .m,  _, b, c, _ => decide (b = c)
  | .o,  a, b, c, e => decide (a < c ∧ b > c ∧ b < e)
  | .fi, a, b, c, e => decide (c > a ∧ b = e)
  | .di, a, b, c, e => decide (c > a ∧ e < b)
  | .s,  a, b, c, e => decide (a = c ∧ b < e)
  | .eq, a, b, c, e => decide (a = c ∧ b = e)
  | .si, a, b, c, e => decide (c = a ∧ e < b)
  | .d,  a, b, c, e => decide (a > c ∧ b < e)
  | .f,  a, b, c, e => decide (a > c ∧ b = e)
  | .oi, a, b, c, e => decide (c < a ∧ e > a ∧ e < b)
  | .mi, a, _, _, e => decide (e = a)
  | .gt, a, _, _, e => decide (e < a)

/-- A claimed instance: intervals A=(a1,a2), B=(b1,b2), C=(c1,c2) with r1(A,B), r2(B,C), r(A,C). -/
structure W where
  r1 : Rel
  r2 : Rel
  r  : Rel
  a1 : Int
  a2 : Int
  b1 : Int
  b2 : Int
  c1 : Int
  c2 : Int

def W.ok (w : W) : Bool :=
  decide (w.a1 < w.a2) && decide (w.b1 < w.b2) && decide (w.c1 < w.c2) &&
  w.r1.holdsB w.a1 w.a2 w.b1 w.b2 && w.r2.holdsB w.b1 w.b2 w.c1 w.c2 &&
  w.r.holdsB w.a1 w.a2 w.c1 w.c2

instance (r : Rel) (t u : Iv) : Decidable (r.holds t u) := by
  cases r <;> simp only [Rel.holds, rLt, rM, rO, rS, rD, rF] <;> infer_instance

end Between
