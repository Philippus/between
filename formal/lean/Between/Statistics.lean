import Between.Table

/-! Statistics of the composition table (Table 4 of Alspaugh, "Allen's Interval Algebra",
https://thomasalspaugh.org/pub/fnd/allen.html), pinned so that a change to `transitivityTable`
fails the build. An entry is compared as a membership mask over `Rel.all`. -/

namespace Between

/-- The entry `table x y` as a membership mask over `Rel.all`. -/
def mask (x y : Rel) : List Bool := Rel.all.map fun r => decide (r ∈ table x y)

/-- The mask of the one-element relation `(q)`. -/
def single (q : Rel) : List Bool := Rel.all.map fun r => decide (r = q)

/-- The 169 entries of the table. -/
def entries : List (List Bool) := Rel.all.flatMap fun x => Rel.all.map fun y => mask x y

/-- The distinct entries. -/
def distinctEntries : List (List Bool) := entries.eraseDups

def size (m : List Bool) : Nat := (m.filter id).length

theorem entries_length : entries.length = 169 := by decide +kernel

/-- Only 27 distinct relations appear as results. -/
theorem distinct_count : distinctEntries.length = 27 := by decide +kernel

/-- Each result has 1, 3, 5, 9 or 13 members, and each of those sizes occurs. -/
theorem result_sizes :
    (∀ m ∈ distinctEntries, size m ∈ [1, 3, 5, 9, 13]) ∧
    (∀ n ∈ [1, 3, 5, 9, 13], ∃ m ∈ distinctEntries, size m = n) := by
  decide +kernel

/-- Table 4b: `(p)` and `(P)` each occur 22 times, `(d)` and `(D)` 9 times, `(e)` once. -/
theorem result_frequencies :
    entries.count (single .lt) = 22 ∧ entries.count (single .gt) = 22 ∧
    entries.count (single .d) = 9 ∧ entries.count (single .di) = 9 ∧
    entries.count (single .eq) = 1 := by
  decide +kernel

end Between
