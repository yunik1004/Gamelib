import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Optimization.Counts

namespace Gamelib.Assignment

variable {A : Type}

/-- Per-unit penalties on either side of a preferred count interval. -/
structure CountCost (A : Type) where
  rule : CountRule A
  shortage : Nat
  excess : Nat

def CountCost.penalty (p : CountCost A) (xs : List A) : Nat :=
  let n := xs.countP p.rule.test
  (p.rule.count.first - n) * p.shortage + (n - p.rule.count.last) * p.excess

theorem CountCost.penalty_eq (p : CountCost A) (xs : List A) :
    p.penalty xs = p.rule.shortage xs * p.shortage + p.rule.excess xs * p.excess := rfl

/-- With positive prices on both sides, zero penalty certifies the count rule. -/
theorem CountCost.penalty_eq_zero_iff (p : CountCost A) (xs : List A)
    (low : 0 < p.shortage) (high : 0 < p.excess) :
    p.penalty xs = 0 ↔ p.rule.accepts xs := by
  rw [penalty_eq,CountRule.accepts_iff]
  simp [Nat.mul_eq_zero,Nat.ne_of_gt low,Nat.ne_of_gt high]

def countCost (prefs : List (CountCost A)) (xs : List A) : Nat :=
  sumBy (fun (p : CountCost A) => p.penalty xs) prefs

private def CountCost.bound (p : CountCost A) (rev : List A) (rows : List (List A)) :=
  let n := rev.countP p.rule.test
  let low := n + rows.countP (fun row => row.all p.rule.test)
  let high := n + rows.countP (fun row => row.any p.rule.test)
  (p.rule.count.first - high) * p.shortage + (low - p.rule.count.last) * p.excess

private theorem bound_le (prefs : List (CountCost A)) (rev : List A)
    {rows : List (List A)} {xs : List A} (picks : Picks rows xs) :
    (prefs.map fun p => p.bound rev rows).sum ≤ countCost prefs (rev.reverse ++ xs) := by
  unfold countCost sumBy
  induction prefs with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    have bounds := Picks.count_bounds p.rule.test picks
    simp only [CountCost.bound,CountCost.penalty,List.countP_append,List.countP_reverse]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

/-- Score complete assignments. The lower bound sees the chosen prefix in
reverse order and the remaining candidate rows after compatibility filtering. -/
structure Objective (A : Type) where
  score : List A → Nat
  bound : List A → List (List A) → Nat
  lower : ∀ rev {rows xs}, Picks rows xs → bound rev rows ≤ score (rev.reverse ++ xs)

/-- Score a whole assignment without assuming a nontrivial lower bound. -/
def Objective.ofScore (score : List A → Nat) : Objective A :=
  ⟨score,fun _ _ => 0,fun _ {_ _} _ => Nat.zero_le _⟩

def Objective.counts (prefs : List (CountCost A)) : Objective A :=
  ⟨countCost prefs,fun rev rows => sumBy (fun (p : CountCost A) => p.bound rev rows) prefs,
    fun rev {_ _} h => bound_le prefs rev h⟩

private def cheapestIn (cost : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => xs.foldl (fun n a => min n (cost a)) (cost x)

private theorem cheapestIn_le (cost : A → Nat) (row : List A) (x : A) (mem : x ∈ row) :
    cheapestIn cost row ≤ cost x := by
  have aux (xs : List A) (n : Nat) (ok : n ≤ cost x ∨ x ∈ xs) :
      xs.foldl (fun m a => min m (cost a)) n ≤ cost x := by
    induction xs generalizing n with
    | nil => simpa using ok
    | cons a xs ih =>
      apply ih
      simp at ok
      rcases ok with h | rfl | h
      · exact Or.inl (Nat.le_trans (Nat.min_le_left _ _) h)
      · exact Or.inl (Nat.min_le_right _ _)
      · exact Or.inr h
  cases row with
  | nil => contradiction
  | cons y ys =>
    apply aux
    rcases List.mem_cons.mp mem with rfl | h
    · exact Or.inl (Nat.le_refl _)
    · exact Or.inr h

/-- Charge once per chosen occurrence. Each unfilled row contributes its
cheapest remaining option to the lower bound. -/
def Objective.additive (cost : A → Nat) : Objective A where
  score xs := (xs.map cost).sum
  bound rev rows := (rev.map cost).sum + (rows.map (cheapestIn cost)).sum
  lower := by
    intro rev rows xs picks
    simp only [List.map_append,List.sum_append,List.map_reverse,List.sum_reverse]
    apply Nat.add_le_add_left
    induction rows generalizing xs with
    | nil => simp
    | cons row rows ih =>
      cases xs with
      | nil => contradiction
      | cons x xs => exact Nat.add_le_add (cheapestIn_le cost row x picks.1) (ih picks.2)

private def Objective.additiveTR (cost : A → Nat) : Objective A where
  score xs := sumBy cost xs
  bound rev rows := sumBy cost rev + sumBy (cheapestIn cost) rows
  lower := (Objective.additive cost).lower

@[csimp] private theorem Objective.additive_fast :
    @Objective.additive = @Objective.additiveTR := rfl

/-- Combine independent charges on the same assignment. -/
def Objective.add (a b : Objective A) : Objective A :=
  ⟨fun xs => a.score xs + b.score xs,fun rev rows => a.bound rev rows + b.bound rev rows,
    fun rev {_ _} h => Nat.add_le_add (a.lower rev h) (b.lower rev h)⟩

/-- An inclusive cap on a separate measure of the same selection. -/
structure Limit (A : Type) where
  measure : Objective A
  maximum : Nat

/-- A score at the maximum still fits. -/
def Limit.accepts (b : Limit A) (xs : List A) := decide (b.measure.score xs ≤ b.maximum)

/-- Smallest increase that would admit this selection. -/
def Limit.excess (b : Limit A) (xs : List A) := b.measure.score xs - b.maximum

theorem Limit.excess_le_iff (b : Limit A) (xs : List A) (extra : Nat) :
    b.excess xs ≤ extra ↔ b.measure.score xs ≤ b.maximum + extra := by
  unfold excess
  omega

theorem Limit.accepts_iff (b : Limit A) (xs : List A) :
    b.accepts xs ↔ b.excess xs = 0 := by
  simp only [accepts,decide_eq_true_eq,excess]
  omega

end Gamelib.Assignment
