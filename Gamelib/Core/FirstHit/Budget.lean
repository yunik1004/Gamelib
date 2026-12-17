import Gamelib.Core.Probability.Bind
import Gamelib.Core.FirstHit.Schedule

/-! Fund a prefix of attempts and track the amount spent before stopping. -/

namespace Gamelib.FirstHit

variable {A : Type} (hit : A → Bool)

/-- The cost is paid before drawing from the table, including on a hit. -/
structure Attempt (A : Type) where
  cost : Nat
  table : Distribution A

/-- Cost of the first n attempts, capped at the end of the schedule. -/
def costThrough (steps : List (Attempt A)) (n : Nat) : Nat :=
  ((steps.take n).map Attempt.cost).sum

private def accumulateCost (total : Nat) : List (Attempt A) → Nat → Nat
  | [], _ | _, 0 => total
  | step :: rest, n+1 => accumulateCost (total + step.cost) rest n

private theorem accumulateCost_eq (steps : List (Attempt A)) (n total : Nat) :
    accumulateCost total steps n = total + costThrough steps n := by
  induction steps generalizing n total with
  | nil => simp [accumulateCost,costThrough]
  | cons step steps ih =>
    cases n <;> simp [accumulateCost,costThrough,ih,Nat.add_assoc]

private def costThroughTR (steps : List (Attempt A)) (n : Nat) :=
  accumulateCost 0 steps n

@[csimp] private theorem costThrough_eq : @costThrough = @costThroughTR := by
  funext A steps n
  rw [costThroughTR,accumulateCost_eq,Nat.zero_add]

private def funded (done budget : Nat) : List (Attempt A) → Nat
  | [] => done
  | step :: steps =>
    if step.cost ≤ budget then funded (done+1) (budget-step.cost) steps else done

/-- Stop before the first unaffordable attempt. Free attempts remain available
when the balance reaches zero. -/
def affordable (steps : List (Attempt A)) (budget : Nat) : Nat := funded 0 budget steps

private theorem funded_iff (steps : List (Attempt A)) (done budget n : Nat) :
    done + n ≤ funded done budget steps ↔ n ≤ steps.length ∧ costThrough steps n ≤ budget := by
  induction steps generalizing done budget n with
  | nil => simp [funded,costThrough]; omega
  | cons step steps ih =>
    rw [funded]
    split
    · rename_i enough
      cases n with
      | zero =>
        have h := (ih (done+1) (budget-step.cost) 0).mpr (by simp [costThrough])
        simp [costThrough]
        omega
      | succ n =>
        rw [show done + (n+1) = done+1+n by omega,ih]
        simp [costThrough,Nat.le_sub_iff_add_le enough,Nat.add_comm]; omega
    · cases n <;> simp [costThrough] <;> omega

theorem affordable_iff (steps : List (Attempt A)) (budget n : Nat) :
    n ≤ affordable steps budget ↔ n ≤ steps.length ∧ costThrough steps n ≤ budget := by
  simpa only [Nat.zero_add,affordable] using funded_iff steps 0 budget n

/-- Cumulative success probability when the next attempt must be paid in full. -/
def probabilityWithin (steps : List (Attempt A)) (budget : Nat) : Rat :=
  let n := affordable steps budget
  probabilityBy hit ((steps.take n).map Attempt.table) n

theorem probabilityWithin_eq (steps : List (Attempt A)) (budget : Nat) :
    probabilityWithin hit steps budget =
      probabilityBy hit (steps.map Attempt.table) (affordable steps budget) := by
  simp only [probabilityWithin,probabilityBy,List.map_take,List.take_take,Nat.min_self]

theorem probabilityWithin_mono (steps : List (Attempt A)) {a b : Nat} (le : a ≤ b) :
    probabilityWithin hit steps a ≤ probabilityWithin hit steps b := by
  rw [probabilityWithin_eq,probabilityWithin_eq]
  apply probabilityBy_mono
  obtain ⟨len,paid⟩ := (affordable_iff steps a _).mp (Nat.le_refl _)
  exact (affordable_iff steps b _).mpr ⟨len,Nat.le_trans paid le⟩

/-- Minimum starting balance to reach the target. Attempts must follow list order. -/
def minimumBudget (steps : List (Attempt A)) (target : Rat) : Option Nat :=
  (firstAtLeast hit (steps.map Attempt.table) target).map (costThrough steps)

theorem minimumBudget_iff (steps : List (Attempt A)) (target : Rat) (budget : Nat) :
    (minimumBudget hit steps target).any (· ≤ budget) ↔
      target ≤ probabilityWithin hit steps budget := by
  rw [probabilityWithin_eq,← firstAtLeast_iff,minimumBudget]
  have spec := firstAtLeast_spec hit (steps.map Attempt.table) target
  cases h : firstAtLeast hit (steps.map Attempt.table) target with
  | none => rfl
  | some n =>
    rw [h] at spec
    have len : n ≤ steps.length := by simpa using spec.1
    simp [affordable_iff,len]

theorem minimumBudget_spec (steps : List (Attempt A)) (target : Rat) :
    match minimumBudget hit steps target with
    | none => ∀ b, ¬ target ≤ probabilityWithin hit steps b
    | some b => target ≤ probabilityWithin hit steps b ∧
        ∀ other, target ≤ probabilityWithin hit steps other → b ≤ other := by
  have eq := minimumBudget_iff hit steps target
  cases h : minimumBudget hit steps target with
  | none => simpa [h] using eq
  | some b =>
    simp only [h,Option.any_some,decide_eq_true_eq] at eq
    exact ⟨(eq b).mp (Nat.le_refl _),fun other => (eq other).mpr⟩

private def costs (steps : List (Attempt A)) :=
  ((steps.map Attempt.cost).scanl (· + ·) 0).toArray

private theorem cost_lookup (steps : List (Attempt A)) (n : Nat) :
    ((costs steps)[min n steps.length]?).getD 0 = costThrough steps n := by
  have short : min n steps.length ≤ (steps.map Attempt.cost).length := by simp only [List.length_map]; exact Nat.min_le_right _ _
  have same : (steps.map Attempt.cost).take (min n steps.length) =
      (steps.map Attempt.cost).take n := by
    by_cases le : n ≤ steps.length
    · rw [Nat.min_eq_left le]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp; omega)]
  simp only [costs,List.getElem?_toArray,List.getElem?_scanl,ite_eq_left short,same,
    Option.getD_some,costThrough,List.map_take,List.sum_eq_foldl]

/-- Joint distribution of the first successful attempt and actual spending.
A run with no hit pays for all funded attempts. -/
def spending (steps : List (Attempt A)) (budget : Nat) : Distribution (Option Nat × Nat) :=
  let paid := steps.take (affordable steps budget)
  let sums := costs paid
  let count := paid.length
  (draw hit (paid.map Attempt.table)).map fun out =>
    (out,(sums[min (out.getD count) count]?).getD 0)

theorem spending_eq (steps : List (Attempt A)) (budget : Nat) :
    let paid := steps.take (affordable steps budget)
    spending hit steps budget =
      (draw hit (paid.map Attempt.table)).map fun out =>
        (out,costThrough paid (out.getD paid.length)) := by
  unfold spending
  dsimp only
  simp only [cost_lookup]

theorem spending_bound (steps : List (Attempt A)) (budget : Nat) :
    ∀ entry ∈ (spending hit steps budget).entries, entry.1.2 ≤ budget := by
  rw [spending_eq]
  intro entry mem
  obtain ⟨⟨out,w⟩,_,rfl⟩ := List.mem_map.mp mem
  let n := affordable steps budget
  let count := out.getD (steps.take n).length
  have le : min count n ≤ n := Nat.min_le_right _ _
  have paid := ((affordable_iff steps budget _).mp le).2
  change costThrough (steps.take n) count ≤ budget
  simpa only [costThrough,List.take_take] using paid

/-- Mean cost, including runs that exhaust the affordable prefix without a hit. -/
def expectedSpend (steps : List (Attempt A)) (budget : Nat) : Rat :=
  (spending hit steps budget).expectation (fun out => (out.2 : Rat))

theorem spending_probability (steps : List (Attempt A)) (budget : Nat) :
    (spending hit steps budget).probability (fun x => x.1.isSome) =
      probabilityWithin hit steps budget := by
  rw [spending_eq,probabilityWithin,← draw_probability hit _ _ (by
    simp only [List.length_map,List.length_take]
    exact Nat.min_le_left _ _)]
  simp only [Distribution.probability,Distribution.expectation,Distribution.map,
    List.map_map,Function.comp_def]

end Gamelib.FirstHit
