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

/-! Basic relations (13 x 13 x 13 cases, checked by the kernel). -/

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

theorem comp_eq_left (A : List Rel) (r : Rel) : r ∈ comp [.eq] A ↔ r ∈ A := by
  simp [mem_comp, table_eq_left]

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

end Between
