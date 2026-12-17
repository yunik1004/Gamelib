namespace Gamelib.SublistCost

variable {A : Type} (cost : A → Nat)

/-- Use the catalog length as the width to prefer fewer entries at equal cost. -/
def costThenLength (width : Nat) (x : A) : Nat :=
  cost x * (width + 1) + 1

/-- Inclusive search limit for `costThenLength` at the original budget. -/
def lengthBudget (width budget : Nat) : Nat :=
  budget * (width + 1) + width

theorem costThenLength_sum (width : Nat) (xs : List A) :
    (xs.map (costThenLength cost width)).sum = (xs.map cost).sum * (width + 1) + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, costThenLength, Nat.add_mul]
    omega

private theorem separate {n m width : Nat} (lt : n < m) :
    n * (width + 1) + width < m * (width + 1) := by
  have gap := Nat.mul_le_mul_right (width + 1) lt
  rw [Nat.succ_mul] at gap
  omega

theorem costThenLength_budget_iff {width : Nat} {xs : List A} (bound : xs.length ≤ width)
    (budget : Nat) :
    (xs.map (costThenLength cost width)).sum ≤ lengthBudget width budget ↔
      (xs.map cost).sum ≤ budget := by
  rw [costThenLength_sum, lengthBudget]
  constructor
  · exact fun h => Nat.le_of_not_lt fun lt => by have := separate (width := width) lt; omega
  · exact fun h => Nat.add_le_add (Nat.mul_le_mul_right _ h) bound

/-- Compare selections by total cost first, then by the number of entries. -/
theorem costThenLength_le_iff {width : Nat} {xs ys : List A}
    (left : xs.length ≤ width) (right : ys.length ≤ width) :
    (xs.map (costThenLength cost width)).sum ≤ (ys.map (costThenLength cost width)).sum ↔
      (xs.map cost).sum ≤ (ys.map cost).sum ∧
      ((xs.map cost).sum = (ys.map cost).sum → xs.length ≤ ys.length) := by
  rw [costThenLength_sum, costThenLength_sum]
  constructor
  · intro best
    constructor
    · apply Nat.le_of_not_lt
      intro lt
      have := separate (width := width) lt
      omega
    · intro eq
      rw [eq] at best
      omega
  · rintro ⟨le, tie⟩
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ le) (tie eq)
    · have := separate (width := width) lt
      omega

end Gamelib.SublistCost
