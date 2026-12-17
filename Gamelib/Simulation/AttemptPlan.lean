import Gamelib.Core.Probability.Evolution
import Gamelib.Core.CompletionCost

namespace Gamelib

/-- The current state determines both the price and the weighted successor states.
Return none when there are no attempts left in this state. -/
structure AttemptPlan (S : Type) where
  goal : S → Bool
  next : S → Option (FirstHit.Attempt S)

namespace AttemptPlan

structure Record (S : Type) where
  state : S
  spent : Nat := 0
  attempts : Nat := 0
  deriving DecidableEq, Repr

inductive Stop where
  | success
  | limit
  | exhausted
  | insufficient (required : Nat)
  deriving DecidableEq, Repr

variable {S : Type} (plan : AttemptPlan S)

section
variable (goal : S → Bool) (choose : Record S → Option (FirstHit.Attempt S))

private def advanceWith (budget : Option Nat) (r : Record S) : Distribution (Record S) :=
  if goal r.state then .certain r
  else match choose r with
    | none => .certain r
    | some step =>
      if budget.all (r.spent + step.cost ≤ ·) then
        step.table.map fun s => ⟨s,r.spent + step.cost,r.attempts+1⟩
      else .certain r

private def reasonWith (budget limit : Nat) (r : Record S) : Option Stop :=
  if goal r.state then some .success
  else if limit ≤ r.attempts then some .limit
  else match choose r with
    | none => some .exhausted
    | some step =>
      if r.spent + step.cost ≤ budget then none else some (.insufficient step.cost)

private theorem run_spec [DecidableEq S] (start : S) (budget limit : Nat) :
    ∀ r ∈ ((Distribution.certain {state := start}).evolve (advanceWith goal choose (some budget))
      limit).entries.map Prod.fst,
      r.spent ≤ budget ∧ r.attempts ≤ limit ∧ (reasonWith goal choose budget limit r).isSome := by
  apply Distribution.evolve_preserves _ _ (fun n r =>
    r.spent ≤ budget ∧ r.attempts ≤ n ∧ (reasonWith goal choose budget n r).isSome)
  · cases h : goal start <;> simp [Distribution.certain,reasonWith,h]
  · rintro n r ⟨paid,count,done⟩ y mem
    unfold advanceWith at mem
    by_cases hit : goal r.state
    · simp [hit,Distribution.certain] at mem
      subst y
      simp [paid,reasonWith,hit]; omega
    cases h : choose r with
    | none =>
      simp [hit,h,Distribution.certain] at mem
      subst y
      simp [paid,reasonWith,hit,h,show ¬ n+1 ≤ r.attempts by omega,show r.attempts ≤ n+1 by omega]
    | some step =>
      by_cases enough : r.spent + step.cost ≤ budget
      · have current : n ≤ r.attempts := by
          apply Classical.byContradiction
          intro past
          simp [reasonWith,hit,h,past,enough] at done
        simp [hit,h,Option.all,enough,Distribution.map] at mem
        obtain ⟨s,_,rfl⟩ := mem
        cases hs : goal s <;> simp [hs,enough,reasonWith,show r.attempts = n by omega]
      · simp [hit,h,Option.all,enough,Distribution.certain] at mem
        subst y
        simp [paid,reasonWith,hit,h,enough,show ¬ n+1 ≤ r.attempts by omega,show r.attempts ≤ n+1 by omega]

end

private def advance := advanceWith plan.goal (fun r => plan.next r.state)

/-- Check completion before the attempt limit. A required amount is the full price
of the next attempt. Return none while another attempt can be made. -/
def stopReason (budget limit : Nat) (r : Record S) : Option Stop :=
  reasonWith plan.goal (fun x => plan.next x.state) budget limit r

variable [DecidableEq S] (start : S)

/-- Final state, amount actually paid and number of draws, including failed runs. -/
def outcomes (budget limit : Nat) : Distribution (Record S) :=
  (Distribution.certain {state := start}).evolve (plan.advance (some budget)) limit

/-- Costs of successful paths when all attempts can be funded. -/
def completionCosts (limit : Nat) : Distribution (Option Nat) :=
  let runs := (Distribution.certain {state := start}).evolve (plan.advance none) limit
  (runs.map fun r => if plan.goal r.state then some r.spent else none).compact

theorem outcomes_spec (budget limit : Nat) :
    ∀ r ∈ (plan.outcomes start budget limit).entries.map Prod.fst,
      r.spent ≤ budget ∧ r.attempts ≤ limit ∧ (plan.stopReason budget limit r).isSome := by
  exact run_spec plan.goal (fun r => plan.next r.state) start budget limit

private def score (budget : Option Nat) (r : Record S) : Rat :=
  if plan.goal r.state && budget.all (r.spent ≤ ·) then 1 else 0

private def value (funds cap : Option Nat) (limit : Nat) :=
  Nat.repeat (fun (v : Record S → Rat) r => (plan.advance funds r).expectation v)
    limit (plan.score cap)

omit [DecidableEq S] in
private theorem too_expensive (budget limit : Nat) (r : Record S) (over : budget < r.spent) :
    plan.value none (some budget) limit r = 0 := by
  induction limit generalizing r with
  | zero => simp [value,Nat.repeat,score,Option.all,Nat.not_le.mpr over]
  | succ n ih =>
    rw [value,Nat.repeat.eq_2]
    change (plan.advance none r).expectation (plan.value none (some budget) n) = 0
    simp only [advance,advanceWith]
    split
    · rw [Distribution.expectation_certain,ih r over]
    split
    · rw [Distribution.expectation_certain,ih r over]
    · simp only [Option.all,↓reduceIte,Distribution.expectation_map]
      exact (congrArg (Distribution.expectation _) (funext fun _ => ih _ (by dsimp; omega))).trans
        (Distribution.expectation_zero _)

omit [DecidableEq S] in
private theorem funding (budget limit : Nat) (r : Record S) (paid : r.spent ≤ budget) :
    plan.value (some budget) none limit r = plan.value none (some budget) limit r := by
  induction limit generalizing r with
  | zero => simp [value,Nat.repeat,score,Option.all,paid]
  | succ n ih =>
    rw [value,value,Nat.repeat.eq_2,Nat.repeat.eq_2]
    change (plan.advance (some budget) r).expectation (plan.value (some budget) none n) =
      (plan.advance none r).expectation (plan.value none (some budget) n)
    simp only [advance,advanceWith]
    by_cases hit : plan.goal r.state
    · simp [hit,Distribution.expectation_certain,ih r paid]
    cases h : plan.next r.state with
    | none => simp [hit,Distribution.expectation_certain,ih r paid]
    | some step =>
      simp only [hit,Option.all,Bool.false_eq_true,↓reduceIte,Distribution.expectation_map]
      split
      · rename_i enough
        rw [Distribution.expectation_map]
        exact congrArg step.table.expectation (funext fun _ => ih _ (of_decide_eq_true enough))
      · rename_i low
        have over : budget < r.spent + step.cost := by simpa using low
        rw [Distribution.expectation_certain]
        have zero : (fun s => plan.value none (some budget) n
            ⟨s,r.spent + step.cost,r.attempts+1⟩) = fun _ => 0 :=
          funext fun _ => plan.too_expensive budget n _ over
        rw [zero,Distribution.expectation_zero]
        clear ih zero
        induction n with
        | zero => simp [value,Nat.repeat,score,hit]
        | succ n prev =>
          rw [value,Nat.repeat.eq_2]
          simp only [advance,advanceWith,hit,h,Option.all,Bool.false_eq_true,↓reduceIte,low,
            Distribution.expectation_certain]
          exact prev

/-- A single completion table answers every starting budget exactly. -/
theorem completionCosts_probability (budget limit : Nat) :
    (plan.completionCosts start limit).chanceWithin budget =
      (plan.outcomes start budget limit).probability (fun r => plan.goal r.state) := by
  unfold completionCosts outcomes Distribution.chanceWithin
  rw [Distribution.probability_compact]
  unfold Distribution.probability
  rw [Distribution.expectation_map,Distribution.expectation_evolve,
    Distribution.expectation_evolve,Distribution.expectation_certain,Distribution.expectation_certain]
  have cap : (fun r : Record S =>
      if (if plan.goal r.state then some r.spent else none).any (· ≤ budget) then (1 : Rat) else 0) =
      plan.score (some budget) := by
    funext r
    cases h : plan.goal r.state <;> simp [score,h]
  rw [cap]
  have plain : plan.score none = fun r => if plan.goal r.state then 1 else 0 := by
    funext r
    simp [score]
  rw [← plain]
  exact (plan.funding budget limit {state := start} (Nat.zero_le _)).symm

end AttemptPlan

/-- Select a draw from the current state, available funds and remaining attempts.
The remaining count includes the draw about to be made. -/
structure AttemptPolicy (S : Type) where
  goal : S → Bool
  choose : S → Nat → Nat → Option (FirstHit.Attempt S)

namespace AttemptPolicy
open AttemptPlan
variable {S : Type} (policy : AttemptPolicy S)

private def select (budget limit : Nat) (r : Record S) :=
  policy.choose r.state (budget - r.spent) (limit - r.attempts)

/-- A policy returning none ends the run with exhausted. An unaffordable choice
ends it with insufficient, without spending or advancing the attempt count. -/
def stopReason (budget limit : Nat) (r : Record S) : Option Stop :=
  reasonWith policy.goal (policy.select budget limit) budget limit r

/-- The weighted transition used by `outcomes`. Terminal states remain fixed.
The caller supplies the horizon through the number of transitions. -/
def transition (budget limit : Nat) (r : Record S) : Distribution (Record S) :=
  advanceWith policy.goal (policy.select budget limit) (some budget) r

/-- Return the next affordable attempt or the reason the policy stops. -/
def offer (budget limit : Nat) (r : Record S) : Except Stop (FirstHit.Attempt S) :=
  if policy.goal r.state then .error .success
  else if limit ≤ r.attempts then .error .limit
  else match policy.select budget limit r with
    | none => .error .exhausted
    | some step =>
      if r.spent + step.cost ≤ budget then .ok step else .error (.insufficient step.cost)

theorem offer_error_iff (budget limit : Nat) (r : Record S) (stop : Stop) :
    policy.offer budget limit r = .error stop ↔ policy.stopReason budget limit r = some stop := by
  unfold offer stopReason reasonWith
  split
  · simp
  split
  · simp
  cases policy.select budget limit r <;> simp
  grind

theorem offer_ok {budget limit : Nat} {r : Record S} {step : FirstHit.Attempt S}
    (ok : policy.offer budget limit r = .ok step) :
    policy.stopReason budget limit r = none ∧ r.spent + step.cost ≤ budget ∧
    r.attempts < limit ∧ policy.transition budget limit r =
      step.table.map (fun s => ⟨s,r.spent+step.cost,r.attempts+1⟩) := by
  unfold offer at ok
  split at ok
  · contradiction
  rename_i miss
  split at ok
  · contradiction
  rename_i left
  split at ok
  · contradiction
  rename_i chosen
  split at ok
  · rename_i paid
    cases ok
    simp [stopReason,reasonWith,transition,advanceWith,miss,left,chosen,paid,Option.all]
    omega
  · contradiction

theorem transition_stopped {budget limit : Nat} {r : Record S} {stop : Stop}
    (left : r.attempts < limit) (done : policy.offer budget limit r = .error stop) :
    policy.transition budget limit r = .certain r := by
  unfold transition advanceWith
  unfold offer at done
  by_cases hit : policy.goal r.state
  · simp [hit]
  cases choice : policy.select budget limit r with
  | none => simp [hit]
  | some step =>
    by_cases paid : r.spent + step.cost ≤ budget
    · simp [hit,choice,paid,Nat.not_le.mpr left] at done
    · simp [hit,paid,Option.all]

variable [DecidableEq S] (start : S)

/-- Reconsider the next draw after every result. -/
def outcomes (budget limit : Nat) : Distribution (Record S) :=
  (Distribution.certain {state := start}).evolve
    (advanceWith policy.goal (policy.select budget limit) (some budget)) limit

theorem outcomes_spec (budget limit : Nat) :
    ∀ r ∈ (policy.outcomes start budget limit).entries.map Prod.fst,
      r.spent ≤ budget ∧ r.attempts ≤ limit ∧ (policy.stopReason budget limit r).isSome :=
  run_spec policy.goal (policy.select budget limit) start budget limit

def successChance (budget limit : Nat) :=
  (policy.outcomes start budget limit).probability (fun r => policy.goal r.state)

private def backward (score : Record S → Rat) (budget limit : Nat) (n : Nat) :=
  Nat.repeat (fun (v : Record S → Rat) r =>
    (advanceWith policy.goal (policy.select budget limit) (some budget) r).expectation v)
    n score

omit [DecidableEq S] in
private theorem stopped (score : Record S → Rat) (budget limit n : Nat) (r : Record S)
    (fixed : advanceWith policy.goal (policy.select budget limit) (some budget) r =
      Distribution.certain r) :
    policy.backward score budget limit n r = score r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [backward,Nat.repeat.eq_2,fixed,Distribution.expectation_certain]
    exact ih

private def evaluate (s : S) (funds : Nat) : Nat → Rat
  | 0 => if policy.goal s then 1 else 0
  | n+1 =>
    if policy.goal s then 1
    else match policy.choose s funds (n+1) with
      | none => 0
      | some step =>
        if step.cost ≤ funds then
          step.table.expectation fun t => evaluate t (funds-step.cost) n
        else 0

omit [DecidableEq S] in
private theorem backward_eq (budget limit n : Nat) (r : Record S)
    (paid : r.spent ≤ budget) (left : limit = r.attempts+n) :
    policy.backward (fun x => if policy.goal x.state then 1 else 0) budget limit n r =
      policy.evaluate r.state (budget-r.spent) n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have remaining : limit-r.attempts = n+1 := by omega
    rw [evaluate]
    by_cases hit : policy.goal r.state
    · rw [policy.stopped _ budget limit _ r (by simp [advanceWith,hit])]
      simp [hit]
    cases h : policy.choose r.state (budget-r.spent) (n+1) with
    | none =>
      rw [policy.stopped _ budget limit _ r (by simp [advanceWith,select,hit,remaining,h])]
    | some step =>
      by_cases ok : step.cost ≤ budget-r.spent
      · have enough : r.spent + step.cost ≤ budget := by omega
        rw [backward,Nat.repeat.eq_2]
        simp only [advanceWith,hit,select,remaining,h,Option.all,decide_eq_true enough,
          ok,Bool.false_eq_true,↓reduceIte,Distribution.expectation_map]
        apply congrArg step.table.expectation
        funext t
        exact (ih ⟨t,r.spent+step.cost,r.attempts+1⟩ enough (by dsimp; omega)).trans
          (by simp [Nat.sub_sub])
      · have low : ¬r.spent + step.cost ≤ budget := by omega
        rw [policy.stopped _ budget limit _ r (by simp [advanceWith,select,hit,remaining,h,low])]
        simp [hit,ok]

private theorem successChance_eq (budget limit : Nat) :
    policy.successChance start budget limit = policy.evaluate start budget limit := by
  unfold successChance outcomes Distribution.probability
  rw [Distribution.expectation_evolve,Distribution.expectation_certain]
  exact policy.backward_eq budget limit limit {state := start} (Nat.zero_le _) (by simp)

theorem successChance_zero (budget : Nat) :
    policy.successChance start budget 0 = if policy.goal start then 1 else 0 := by
  rw [successChance_eq,evaluate]

/-- Success depends on the selected draw and the policy run with its price deducted.
Each successful transition consumes one attempt, including a free draw. -/
theorem successChance_step (budget n : Nat) :
    policy.successChance start budget (n+1) =
      if policy.goal start then 1
      else match policy.choose start budget (n+1) with
        | none => 0
        | some step =>
          if step.cost ≤ budget then
            step.table.expectation fun t => policy.successChance t (budget-step.cost) n
          else 0 := by
  simp only [successChance_eq]
  rw [evaluate]

/-- Mean total cost over all runs, including failures. -/
def expectedSpend (budget limit : Nat) :=
  (policy.outcomes start budget limit).expectation fun r => (r.spent : Rat)

private def spendValue (s : S) (funds : Nat) : Nat → Rat
  | 0 => 0
  | n+1 =>
    if policy.goal s then 0
    else match policy.choose s funds (n+1) with
      | none => 0
      | some step =>
        if step.cost ≤ funds then
          step.cost + step.table.expectation fun t => spendValue t (funds-step.cost) n
        else 0

omit [DecidableEq S] in
private theorem backward_spend (budget limit n : Nat) (r : Record S)
    (paid : r.spent ≤ budget) (left : limit = r.attempts+n) :
    policy.backward (fun x => (x.spent : Rat)) budget limit n r =
      r.spent + policy.spendValue r.state (budget-r.spent) n := by
  induction n generalizing r with
  | zero => simp [backward,Nat.repeat.eq_1,spendValue,Rat.add_zero]
  | succ n ih =>
    have remaining : limit-r.attempts = n+1 := by omega
    rw [spendValue]
    by_cases hit : policy.goal r.state
    · rw [policy.stopped _ budget limit _ r (by simp [advanceWith,hit])]
      simp [hit,Rat.add_zero]
    cases h : policy.choose r.state (budget-r.spent) (n+1) with
    | none =>
      rw [policy.stopped _ budget limit _ r (by simp [advanceWith,select,hit,remaining,h])]
      simp [hit,Rat.add_zero]
    | some step =>
      by_cases ok : step.cost ≤ budget-r.spent
      · have enough : r.spent + step.cost ≤ budget := by omega
        rw [backward,Nat.repeat.eq_2]
        simp only [advanceWith,hit,select,remaining,h,Option.all,decide_eq_true enough,
          ok,Bool.false_eq_true,↓reduceIte,Distribution.expectation_map]
        rw [← Rat.add_assoc,← Distribution.expectation_add_const]
        apply congrArg step.table.expectation
        funext t
        exact (ih ⟨t,r.spent+step.cost,r.attempts+1⟩ enough (by dsimp; omega)).trans
          (by simp [Nat.sub_sub,Rat.natCast_add])
      · have low : ¬r.spent + step.cost ≤ budget := by omega
        rw [policy.stopped _ budget limit _ r (by simp [advanceWith,select,hit,remaining,h,low])]
        simp [hit,ok,Rat.add_zero]

private theorem expectedSpend_eq (budget limit : Nat) :
    policy.expectedSpend start budget limit = policy.spendValue start budget limit := by
  unfold expectedSpend outcomes
  rw [Distribution.expectation_evolve,Distribution.expectation_certain]
  simpa [backward,Rat.zero_add] using policy.backward_spend budget limit limit {state := start} (Nat.zero_le _) (by simp)

theorem expectedSpend_zero (budget : Nat) :
    policy.expectedSpend start budget 0 = 0 := by
  rw [expectedSpend_eq,spendValue]

/-- Charge the chosen draw once, even when its result misses the goal. -/
theorem expectedSpend_step (budget n : Nat) :
    policy.expectedSpend start budget (n+1) =
      if policy.goal start then 0
      else match policy.choose start budget (n+1) with
        | none => 0
        | some step =>
          if step.cost ≤ budget then
            step.cost + step.table.expectation fun t => policy.expectedSpend t (budget-step.cost) n
          else 0 := by
  simp only [expectedSpend_eq]
  rw [spendValue]

private def scan (test : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => if test lo then some lo else none
  | n+1 => if test lo then some lo else scan test (lo+1) n

private theorem scan_spec (test : Nat → Bool) (lo n : Nat) :
    match scan test lo n with
    | none => ∀ k, lo ≤ k → k ≤ lo+n → ¬test k
    | some k => lo ≤ k ∧ k ≤ lo+n ∧ test k ∧ ∀ j, lo ≤ j → j < k → ¬test j := by
  induction n generalizing lo with
  | zero => rw [scan]; split <;> grind
  | succ n ih =>
    rw [scan]
    split
    · grind
    · specialize ih (lo+1)
      cases h : scan test (lo+1) n <;> rw [h] at ih <;> grind

/-- Search from zero through the inclusive cap. More money can change the policy's
choice for the worse, so a failed test cannot exclude smaller budgets. -/
def minimumBudget (limit cap : Nat) (target : Rat) :=
  scan (fun budget => decide (target ≤ policy.successChance start budget limit)) 0 cap

theorem minimumBudget_spec (limit cap : Nat) (target : Rat) :
    match policy.minimumBudget start limit cap target with
    | none => ∀ k, k ≤ cap → ¬target ≤ policy.successChance start k limit
    | some k => k ≤ cap ∧ target ≤ policy.successChance start k limit ∧
        ∀ j, j < k → ¬target ≤ policy.successChance start j limit := by
  unfold minimumBudget
  have spec := scan_spec (fun budget => decide (target ≤ policy.successChance start budget limit))
    0 cap
  split <;> rename_i h <;> rw [h] at spec <;> simpa using spec

end AttemptPolicy

namespace AttemptPlan
variable {S : Type} (plan : AttemptPlan S)

/-- Evaluate a state-only plan through the policy interface. -/
def toPolicy : AttemptPolicy S := ⟨plan.goal,fun s _ _ => plan.next s⟩

theorem toPolicy_outcomes [DecidableEq S] (start : S) (budget limit : Nat) :
    plan.toPolicy.outcomes start budget limit = plan.outcomes start budget limit := rfl

theorem toPolicy_successChance [DecidableEq S] (start : S) (budget limit : Nat) :
    plan.toPolicy.successChance start budget limit =
      (plan.completionCosts start limit).chanceWithin budget :=
  (plan.completionCosts_probability start budget limit).symm

end AttemptPlan
end Gamelib
