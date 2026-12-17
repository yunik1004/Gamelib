import Gamelib.Core.FirstHit.Schedule
import Gamelib.Core.FirstHit.Streak
import Gamelib.Core.FirstHit.Reach
import Gamelib.Core.Probability.Expectation
import Gamelib.Core.Tickets.Count

/-! Compare finite schedules with the first reward in a resetting streak. -/

namespace Gamelib.FirstHit
variable {A : Type} (hit : A → Bool)

private theorem meanPrefix (ds : List (Distribution A)) (n : Nat) :
    (draw hit ds).expectation (fun out => (min n (out.getD n) : Nat)) =
      ((List.range n).map fun i => 1 - probabilityBy hit ds i).sum := by
  induction n with
  | zero => simp [Distribution.expectation_zero]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      ← ih,probabilityBy_eq,← (draw hit ds).probability_add_complement (unresolved n),
      Rat.add_sub_cancel,Distribution.probability,← Distribution.expectation_add]
    apply congrArg (draw hit ds).expectation
    funext out
    cases out with
    | none => simp [unresolved,Rat.natCast_add]
    | some i =>
      by_cases h : n < i
      · simp [unresolved,h,Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left h,Rat.natCast_add]
      · have le := Nat.le_of_not_lt h
        simp [unresolved,h,Nat.min_eq_right le,Nat.min_eq_right (Nat.le_succ_of_le le),Rat.add_zero]

/-- Each attempt costs one unit on runs that missed all earlier attempts. -/
theorem expectedAttempts_eq_sum (ds : List (Distribution A)) :
    expectedAttempts hit ds =
      ((List.range ds.length).map fun i => 1 - probabilityBy hit ds i).sum := by
  rw [← meanPrefix]
  apply Distribution.expectation_congr
  intro out w entry _
  have key : out ∈ (draw hit ds).entries.map Prod.fst := List.mem_map_of_mem entry
  rw [draw_keys] at key
  cases out with
  | none => simp
  | some i =>
    simp [List.mem_range'] at key
    simp [Nat.min_eq_right (show i ≤ ds.length by omega)]

namespace Streak
variable (tables : List (Distribution A))

/-- Cut the finite schedule at the same deadline as the streak. The means agree
even when some runs miss every draw in that prefix. -/
theorem expectedSteps_eq_expectedAttempts (carry n : Nat) (le : n ≤ (tables.drop carry).length) :
    expectedSteps (step hit tables) (fun s => 0 < s.hits) ⟨0,carry⟩ n =
      expectedAttempts hit ((tables.drop carry).take n) := by
  rw [expectedSteps_eq_sum,expectedAttempts_eq_sum,List.length_take,Nat.min_eq_left le]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  rw [reached_eq_probabilityBy hit tables carry i (by omega)]
  simp only [probabilityBy,List.take_take,Nat.min_eq_left (Nat.le_of_lt h)]

/-- Only runs that exhaust the remaining schedule pay for the forced draw.
Further draws cannot change the time of the first reward. -/
theorem expectedSteps_after_schedule (carry n : Nat) (late : (tables.drop carry).length < n) :
    expectedSteps (step hit tables) (fun s => 0 < s.hits) ⟨0,carry⟩ n =
      expectedAttempts hit (tables.drop carry) +
        (1 - probabilityBy hit (tables.drop carry) (tables.drop carry).length) := by
  have done := reached_after_schedule hit tables carry ((tables.drop carry).length+1) (by omega)
  rw [expectedSteps_of_reached _ _ _ late done,expectedSteps_succ,
    expectedSteps_eq_expectedAttempts hit tables carry _ (Nat.le_refl _),
    reached_eq_probabilityBy hit tables carry _ (Nat.le_refl _),List.take_length]

end Streak
end Gamelib.FirstHit
