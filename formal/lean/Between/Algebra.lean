import Between.Proofs

/-! The algebraic laws of Allen's interval algebra (Alspaugh, "Allen's Interval Algebra",
https://thomasalspaugh.org/pub/fnd/allen.html), checked for `transitivityTable` lifted to sets of
relations. A set of relations is a `List Rel`, read up to membership. -/

namespace Between

/-- Composition of general relations: the union of the table entries of all basic pairs. -/
def comp (A B : List Rel) : List Rel := A.flatMap fun x => B.flatMap fun y => table x y

/-- The converse of a general relation. -/
def conv (A : List Rel) : List Rel := A.map Rel.inverse

theorem mem_comp {A B : List Rel} {r : Rel} :
    r ∈ comp A B ↔ ∃ x ∈ A, ∃ y ∈ B, r ∈ table x y := by
  simp [comp, List.mem_flatMap]

theorem mem_conv {A : List Rel} {r : Rel} : r ∈ conv A ↔ r.inverse ∈ A := by
  simp only [conv, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; rwa [inverse_inverse]
  · intro h; exact ⟨r.inverse, h, inverse_inverse r⟩

/-! Basic relations (at most 13^4 cases, checked by the kernel). -/

/-- `e` is a left identity. -/
theorem table_eq_left (x : Rel) : table .eq x = [x] := by cases x <;> rfl

/-- `e` is a right identity. -/
theorem table_eq_right (x : Rel) : table x .eq = [x] := by cases x <;> rfl

/-- Converse of a composition: `!(x.y) = !y.!x`. -/
theorem table_converse :
    ∀ x ∈ Rel.all, ∀ y ∈ Rel.all, ∀ r ∈ Rel.all,
      (r ∈ table x y ↔ r.inverse ∈ table y.inverse x.inverse) := by
  decide +kernel

/-- Associativity of composition on basic relations. -/
theorem table_assoc :
    ∀ x ∈ Rel.all, ∀ y ∈ Rel.all, ∀ z ∈ Rel.all, ∀ r ∈ Rel.all,
      ((∃ u ∈ table x y, r ∈ table u z) ↔ (∃ v ∈ table y z, r ∈ table x v)) := by
  decide +kernel

/-! General relations. -/

/-- `e` is a left identity of composition of general relations. -/
theorem comp_eq_left (A : List Rel) (r : Rel) : r ∈ comp [.eq] A ↔ r ∈ A := by
  simp [mem_comp, table_eq_left]

/-- `e` is a right identity of composition of general relations. -/
theorem comp_eq_right (A : List Rel) (r : Rel) : r ∈ comp A [.eq] ↔ r ∈ A := by
  simp [mem_comp, table_eq_right]

/-- Associativity of composition. -/
theorem comp_assoc (A B C : List Rel) (r : Rel) :
    r ∈ comp (comp A B) C ↔ r ∈ comp A (comp B C) := by
  simp only [mem_comp]
  constructor
  · rintro ⟨w, ⟨x, hx, y, hy, hw⟩, z, hz, hr⟩
    obtain ⟨v, hv, hrv⟩ := (table_assoc x x.mem_all y y.mem_all z z.mem_all r r.mem_all).mp ⟨w, hw, hr⟩
    exact ⟨x, hx, v, ⟨y, hy, z, hz, hv⟩, hrv⟩
  · rintro ⟨x, hx, v, ⟨y, hy, z, hz, hv⟩, hr⟩
    obtain ⟨w, hw, hrw⟩ := (table_assoc x x.mem_all y y.mem_all z z.mem_all r r.mem_all).mpr ⟨v, hv, hr⟩
    exact ⟨w, ⟨x, hx, y, hy, hw⟩, z, hz, hrw⟩

/-- Composition distributes over union (on the left). -/
theorem comp_union_left (A B C : List Rel) (r : Rel) :
    r ∈ comp (A ++ B) C ↔ r ∈ comp A C ∨ r ∈ comp B C := by
  simp only [mem_comp, List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, y, hy, h⟩
    · exact .inl ⟨x, hx, y, hy, h⟩
    · exact .inr ⟨x, hx, y, hy, h⟩
  · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
    · exact ⟨x, .inl hx, y, hy, h⟩
    · exact ⟨x, .inr hx, y, hy, h⟩

/-- Composition distributes over union (on the right). -/
theorem comp_union_right (A B C : List Rel) (r : Rel) :
    r ∈ comp A (B ++ C) ↔ r ∈ comp A B ∨ r ∈ comp A C := by
  simp only [mem_comp, List.mem_append]
  constructor
  · rintro ⟨x, hx, y, hy | hy, h⟩
    · exact .inl ⟨x, hx, y, hy, h⟩
    · exact .inr ⟨x, hx, y, hy, h⟩
  · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
    · exact ⟨x, hx, y, .inl hy, h⟩
    · exact ⟨x, hx, y, .inr hy, h⟩

/-- `!(A.B) = !B.!A`. -/
theorem conv_comp (A B : List Rel) (r : Rel) : r ∈ conv (comp A B) ↔ r ∈ comp (conv B) (conv A) := by
  rw [mem_conv, mem_comp, mem_comp]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    have h' := (table_converse x x.mem_all y y.mem_all r.inverse r.inverse.mem_all).mp h
    rw [inverse_inverse] at h'
    exact ⟨y.inverse, mem_conv.mpr (by rwa [inverse_inverse]), x.inverse,
      mem_conv.mpr (by rwa [inverse_inverse]), h'⟩
  · rintro ⟨y, hy, x, hx, h⟩
    have h' := (table_converse y y.mem_all x x.mem_all r r.mem_all).mp h
    exact ⟨x.inverse, mem_conv.mp hx, y.inverse, mem_conv.mp hy, h'⟩

/-- Converse is an involution on general relations. -/
theorem conv_conv (A : List Rel) (r : Rel) : r ∈ conv (conv A) ↔ r ∈ A := by
  simp [mem_conv, inverse_inverse]

/-! Inference. A general relation `A` holds between `t` and `u` when some member of `A` does. -/

/-- `A` holds between `t` and `u`. -/
def HoldsIn (A : List Rel) (t u : Iv) : Prop := ∃ r ∈ A, r.holds t u

/-- Soundness of composition: if `A` holds between `t` and `u` and `B` between `u` and `v`, then
`A.B` holds between `t` and `v`. This is the step that path consistency repeats. -/
theorem comp_sound (A B : List Rel) (t u v : Iv) (h1 : HoldsIn A t u) (h2 : HoldsIn B u v) :
    HoldsIn (comp A B) t v := by
  obtain ⟨x, hx, hxh⟩ := h1
  obtain ⟨y, hy, hyh⟩ := h2
  obtain ⟨r, hr, -⟩ := exactly_one t v
  exact ⟨r, mem_comp.mpr ⟨x, hx, y, hy, table_sound x y r t u v hxh hyh hr⟩, hr⟩

/-- Tightness of composition: every relation in `A.B` is realized by some intervals `t`, `u`, `v`
with a member of `A` between `t` and `u` and a member of `B` between `u` and `v`. The intervals are chosen for
each member: it does not say that every `t`, `v` related by `r` has an intermediate `u` (false over `Int`, see the
README). -/
theorem comp_tight (A B : List Rel) (r : Rel) (hr : r ∈ comp A B) :
    ∃ t u v : Iv, HoldsIn A t u ∧ HoldsIn B u v ∧ r.holds t v := by
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_comp.mp hr
  obtain ⟨t, u, v, h1, h2, h3⟩ := table_tight x y r hxy
  exact ⟨t, u, v, ⟨x, hx, h1⟩, ⟨y, hy, h2⟩, h3⟩

/-- A chain continuing from some interval: each step is a relation and the interval it leads to. -/
abbrev Steps := List (List Rel × Iv)

/-- Each step's relation holds between the interval before it and the interval after it. -/
def PathHolds : Iv → Steps → Prop
  | _, [] => True
  | t, (B, u) :: rest => HoldsIn B t u ∧ PathHolds u rest

/-- The interval at the end of the chain. -/
def Steps.last : Iv → Steps → Iv
  | t, [] => t
  | _, (_, u) :: rest => Steps.last u rest

/-- `A` composed with the relations of every step. -/
def compSteps (A : List Rel) : Steps → List Rel
  | [] => A
  | (B, _) :: rest => compSteps (comp A B) rest

/-- Soundness of a chain `a0 (r1) a1 ... (rn) an` with n >= 1: `A` is `r1` between `t = a0` and `u = a1`, and `steps`
are the rest. `r1.r2. ... .rn` holds between `a0` and `an`. -/
theorem chain_sound : ∀ (steps : Steps) (A : List Rel) (t u : Iv),
    HoldsIn A t u → PathHolds u steps → HoldsIn (compSteps A steps) t (Steps.last u steps)
  | [], _, _, _, h, _ => h
  | (B, w) :: rest, A, t, u, h, ⟨hB, hrest⟩ =>
    chain_sound rest (comp A B) t w (comp_sound A B t u w h hB) hrest

end Between
