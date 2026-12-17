/-! Minimum opening balances and settlement of ordered cash flows. -/

namespace Gamelib.Budget

/-- Signed changes in settlement order. No borrowing between settlements. -/
def required : List Int → Int
  | [] => 0
  | delta :: rest => max 0 (required rest - delta)

theorem required_nonneg (xs : List Int) : 0 ≤ required xs := by
  cases xs <;> simp only [required] <;> omega

/-- The first batch's net change offsets the second batch's reserve. -/
theorem required_append (xs ys : List Int) :
    required (xs ++ ys) = max (required xs) (required ys - xs.sum) := by
  induction xs with
  | nil => simp [required, Int.max_eq_right (required_nonneg ys)]
  | cons d ds ih =>
    simp only [List.cons_append, required, ih, List.sum_cons]
    omega

-- Track the largest deficit seen so far without retaining the call stack.
private def reserveFrom (peak balance : Int) : List Int → Int
  | [] => max peak (-balance)
  | delta :: rest => reserveFrom (max peak (-balance)) (balance + delta) rest

private theorem reserveFrom_eq (peak balance : Int) (xs : List Int) :
    reserveFrom peak balance xs = max peak (required xs - balance) := by
  induction xs generalizing peak balance with
  | nil => simp [reserveFrom, required]
  | cons d ds ih =>
    rw [reserveFrom, ih, required]
    omega

private def requiredTR := reserveFrom 0 0

@[csimp] private theorem required_eq : required = requiredTR := by
  unfold requiredTR
  funext xs
  rw [reserveFrom_eq]
  have := required_nonneg xs
  omega

def solvent (initial : Int) : List Int → Prop
  | [] => 0 ≤ initial
  | delta :: rest => 0 ≤ initial ∧ solvent (initial + delta) rest

/-- The reserve is both necessary and sufficient, including the opening balance. -/
theorem solvent_iff (initial : Int) (changes : List Int) :
    solvent initial changes ↔ required changes ≤ initial := by
  induction changes generalizing initial with
  | nil => simp [solvent, required]
  | cons d ds ih =>
    rw [solvent, required, ih]
    omega

/-- Return the final balance in one pass. Reject a negative opening balance or any
intermediate deficit, even if a later deposit would cover it. -/
def closing? (cash : Int) : List Int → Option Int
  | [] => if cash < 0 then none else some cash
  | delta :: rest => if cash < 0 then none else closing? (cash + delta) rest

theorem closing_eq (cash : Int) (xs : List Int) :
    closing? cash xs = if required xs ≤ cash then some (cash + xs.sum) else none := by
  induction xs generalizing cash with
  | nil => simp [closing?,required]; split <;> split <;> first | rfl | omega
  | cons d ds ih =>
    simp only [closing?,ih,required,List.sum_cons,Int.add_assoc]
    grind

theorem closing_isSome (cash : Int) (xs : List Int) :
    (closing? cash xs).isSome ↔ solvent cash xs := by
  rw [closing_eq, solvent_iff]
  split <;> simp_all

theorem solvent_append (cash : Int) (xs ys : List Int) :
    solvent cash (xs ++ ys) ↔ solvent cash xs ∧ solvent (cash + xs.sum) ys := by
  simp only [solvent_iff, required_append]
  omega

/-- Chain two settlement batches. A rejected first batch cannot be refinanced by the second. -/
theorem closing_append (cash : Int) (xs ys : List Int) :
    closing? cash (xs ++ ys) = (closing? cash xs).bind (fun next => closing? next ys) := by
  induction xs generalizing cash with
  | nil =>
    simp only [List.nil_append, closing?]
    split
    · cases ys <;> simp_all [closing?]
    · rfl
  | cons d ds ih =>
    simp only [List.cons_append, closing?]
    split <;> simp [ih]

end Gamelib.Budget
