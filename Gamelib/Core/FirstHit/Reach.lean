import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Expectation
import Gamelib.Core.Probability.Compact
import Gamelib.Core.Probability.Evolution
import Gamelib.Core.Tickets.Count
import Gamelib.Core.Threshold.Basic

/-! Stop a stochastic process at its first goal state or the deadline. -/

namespace Gamelib.FirstHit
variable {S : Type} (step : S → Distribution S) (goal : S → Bool)

private def tickUntil (x : Nat × S) : Distribution (Nat × S) :=
  if goal x.2 then .certain x else (step x.2).map (fun s => (x.1+1,s))

variable [DecidableEq S]

/-- Joint distribution of elapsed steps and state at first success or timeout.
Check the start at time zero and the last state at the inclusive deadline.
Apply `goal` to the returned state to distinguish a last-step win from a timeout. -/
def runUntil (start : S) (deadline : Nat) :=
  (Distribution.certain (0,start)).evolve (tickUntil step goal) deadline

/-- Only a successful run can stop early. -/
theorem runUntil_time (start : S) (deadline : Nat) {x : Nat × S}
    (mem : x ∈ (runUntil step goal start deadline).entries.map Prod.fst) :
    x.1 ≤ deadline ∧ (x.1 < deadline → goal x.2) := by
  refine Distribution.evolve_preserves (Distribution.certain (0,start)) (tickUntil step goal)
    (fun n y => y.1 ≤ n ∧ (y.1 < n → goal y.2)) ?_ ?_ deadline x mem
  · simp [Distribution.certain]
  · intro n y ih z hz
    by_cases h : goal y.2
    · simp [tickUntil,h,Distribution.certain] at hz
      subst z
      exact ⟨Nat.le_succ_of_le ih.1,fun _ => h⟩
    · rw [tickUntil,ite_eq_right h] at hz
      simp only [Distribution.map,List.map_map,List.mem_map,
        Function.comp_def] at hz
      obtain ⟨⟨s,w⟩,_,rfl⟩ := hz
      have eq : y.1 = n := by grind
      simp [eq]

/-- Probability of ever meeting the goal through the deadline, including time zero. -/
def reached (start : S) (deadline : Nat) : Rat :=
  (runUntil step goal start deadline).probability (fun x => goal x.2)

theorem reached_zero (start : S) :
    reached step goal start 0 = if goal start then 1 else 0 := by
  unfold reached runUntil Distribution.probability
  rw [Distribution.expectation_evolve,Nat.repeat.eq_1,Distribution.expectation_certain]

theorem reached_succ (start : S) (n : Nat) :
    reached step goal start (n+1) =
      if goal start then 1 else (step start).expectation (fun s => reached step goal s n) := by
  let score := fun x : Nat × S => if goal x.2 then (1 : Rat) else 0
  let back := fun f x => (tickUntil step goal x).expectation f
  have aux (k : Nat) (i : Nat) (s : S) :
      Nat.repeat back k score (i,s) = reached step goal s k ∧
      (goal s → Nat.repeat back k score (i,s) = 1) := by
    induction k generalizing i s with
    | zero => simp [Nat.repeat.eq_1,score,reached_zero]
    | succ k ih =>
      have eq (j : Nat) : Nat.repeat back (k+1) score (j,s) =
          if goal s then 1 else (step s).expectation (fun t => reached step goal t k) := by
        rw [Nat.repeat.eq_2]
        simp only [back,tickUntil]
        split
        · rename_i h
          rw [Distribution.expectation_certain]
          exact (ih j s).2 h
        · rw [Distribution.expectation_map]
          exact congrArg (step s).expectation (funext fun t => (ih (j+1) t).1)
      rw [eq]
      constructor
      · unfold reached runUntil Distribution.probability
        rw [Distribution.expectation_evolve,Distribution.expectation_certain]
        exact (eq 0).symm
      · intro h; simp [h]
  rw [← (aux (n+1) 0 start).1,Nat.repeat.eq_2]
  simp only [back,tickUntil]
  split
  · rename_i h
    rw [Distribution.expectation_certain]
    exact (aux n 0 start).2 h
  · rw [Distribution.expectation_map]
    exact congrArg (step start).expectation (funext fun t => (aux n 1 t).1)

/-- If every positive-weight transition from a goal stays in the goal set,
the probability of a visit equals the probability of ending in that set. -/
theorem reached_eq_evolve
    (stable : ∀ s, goal s → ∀ t w, (t,w) ∈ (step s).entries → 0 < w → goal t)
    (start : S) (n : Nat) :
    reached step goal start n =
      ((Distribution.certain start).evolve step n).probability goal := by
  unfold Distribution.probability
  rw [Distribution.expectation_evolve,Distribution.expectation_certain]
  induction n generalizing start with
  | zero => rw [reached_zero,Nat.repeat.eq_1]
  | succ n ih =>
    rw [reached_succ,Nat.repeat.eq_2]
    split
    · rename_i ok
      refine ((step start).expectation_const 1).symm.trans ?_
      apply Distribution.expectation_congr
      intro t w entry pos
      have yes := stable start ok t w entry pos
      rw [← ih]
      cases n <;> simp [reached_zero,reached_succ,yes]
    · exact congrArg (step start).expectation (funext ih)

/-- Probability of first reaching the goal exactly at step n. A timeout at n contributes zero. -/
def atStep (start : S) (n : Nat) : Rat :=
  (runUntil step goal start n).probability (fun x => x.1 == n && goal x.2)

/-- A successful start counts as a hit at step zero. -/
theorem atStep_zero (start : S) :
    atStep step goal start 0 = reached step goal start 0 := by
  unfold atStep reached runUntil Distribution.probability
  rw [Distribution.expectation_evolve,Distribution.expectation_evolve,Nat.repeat.eq_1,
    Nat.repeat.eq_1,Distribution.expectation_certain,Distribution.expectation_certain]
  rfl

private theorem earlier (start : S) (n : Nat) :
    (runUntil step goal start (n+1)).probability (fun x => x.1 != n+1 && goal x.2) =
      reached step goal start n := by
  let d := runUntil step goal start n
  change ((d.bind (tickUntil step goal)).compact).probability _ = d.probability _
  rw [Distribution.probability_compact,Distribution.probability_bind]
  apply Distribution.expectation_congr
  intro x w entry _
  have time := runUntil_time step goal start n (List.mem_map_of_mem (f := Prod.fst) entry)
  change x.1 ≤ n ∧ (x.1 < n → goal x.2) at time
  by_cases h : goal x.2
  · have ne : x.1 ≠ n+1 := by omega
    simp [tickUntil,h,Distribution.probability,Distribution.expectation_certain,ne]
  · have eq : x.1 = n := by have := mt time.2 h; omega
    simp [tickUntil,h,Distribution.probability,Distribution.expectation_map,eq,
      Distribution.expectation_zero]

/-- Extending a deadline adds only the runs whose first success occurs on the new step. -/
theorem reached_succ_eq_add (start : S) (n : Nat) :
    reached step goal start (n+1) = reached step goal start n + atStep step goal start (n+1) := by
  rw [← earlier step goal start n]
  unfold reached atStep Distribution.probability
  rw [← Distribution.expectation_add]
  apply congrArg (runUntil step goal start (n+1)).expectation
  funext x
  by_cases h : x.1 = n+1 <;> simp [h,Rat.zero_add,Rat.add_zero]

/-- Sum the exact first-hit probabilities from zero through the inclusive deadline. -/
theorem sum_atStep (start : S) (deadline : Nat) :
    ((List.range (deadline+1)).map (atStep step goal start)).sum =
      reached step goal start deadline := by
  induction deadline with
  | zero => simp [atStep_zero,Rat.add_zero]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,reached_succ_eq_add]
    simp [Rat.add_zero]

/-- The increase in cumulative probability isolates the newly successful runs. -/
theorem atStep_succ (start : S) (n : Nat) :
    atStep step goal start (n+1) = reached step goal start (n+1) - reached step goal start n := by
  rw [reached_succ_eq_add,Rat.add_comm,Rat.add_sub_cancel]

theorem reached_mono (start : S) {a b : Nat} (le : a ≤ b) :
    reached step goal start a ≤ reached step goal start b := by
  induction le with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    apply Rat.le_trans ih
    rw [reached_succ_eq_add]
    have pos : 0 ≤ atStep step goal start (n+1) := (Distribution.probability_bounds _ _).1
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := reached step goal start n)).mpr pos

/-- Mean steps until the first hit or the deadline. Every timeout costs the full
deadline, even when the goal has become unreachable. A successful start costs zero. -/
def expectedSteps (start : S) (deadline : Nat) : Rat :=
  (runUntil step goal start deadline).expectation fun x => x.1

theorem expectedSteps_zero (start : S) : expectedSteps step goal start 0 = 0 := by
  unfold expectedSteps runUntil
  rw [Distribution.expectation_evolve,Nat.repeat.eq_1,Distribution.expectation_certain]
  rfl

/-- Only runs still waiting for a hit pay for one more step. -/
theorem expectedSteps_succ (start : S) (n : Nat) :
    expectedSteps step goal start (n+1) =
      expectedSteps step goal start n + (1 - reached step goal start n) := by
  let d := runUntil step goal start n
  have miss : 1 - reached step goal start n = d.probability (fun x => !goal x.2) := by
    change 1 - d.probability (fun x => goal x.2) = _
    rw [← d.probability_compl (fun x => goal x.2),Rat.add_sub_cancel]
  rw [miss]
  change ((d.bind (tickUntil step goal)).compact).expectation _ =
    d.expectation _ + d.probability _
  rw [Distribution.expectation_compact,Distribution.expectation_bind,
    Distribution.probability,← Distribution.expectation_add]
  apply congrArg d.expectation
  funext x
  cases h : goal x.2 with
  | true => simp [tickUntil,h,Distribution.expectation_certain,Rat.add_zero]
  | false =>
    simp [tickUntil,h,Distribution.expectation_map,Rat.natCast_add,Distribution.expectation_const]

/-- Timeouts cap the mean even when some runs never reach the goal. -/
theorem expectedSteps_bounds (start : S) (deadline : Nat) :
    0 ≤ expectedSteps step goal start deadline ∧
      expectedSteps step goal start deadline ≤ deadline := by
  let d := runUntil step goal start deadline
  unfold expectedSteps
  constructor
  · rw [← d.expectation_zero]
    exact d.expectation_mono fun _ _ => Rat.natCast_nonneg
  · rw [← d.expectation_const deadline]
    exact d.expectation_mono fun x mem =>
      Rat.natCast_le_natCast.mpr (runUntil_time step goal start deadline mem).1

/-- Sum the probabilities of needing another step, excluding the final deadline. -/
theorem expectedSteps_eq_sum (start : S) (deadline : Nat) :
    expectedSteps step goal start deadline =
      ((List.range deadline).map fun i => 1 - reached step goal start i).sum := by
  induction deadline with
  | zero => simp [expectedSteps_zero]
  | succ n ih =>
    rw [expectedSteps_succ,ih,List.range_succ,List.map_append,List.sum_append]
    simp [Rat.add_zero]

/-- Once success is certain, extending the deadline cannot increase the mean. -/
theorem expectedSteps_of_reached (start : S) {a b : Nat} (le : a ≤ b)
    (done : reached step goal start a = 1) :
    expectedSteps step goal start b = expectedSteps step goal start a := by
  induction le with
  | refl => rfl
  | @step n le ih =>
    have full : reached step goal start n = 1 := by
      apply Rat.le_antisymm (Distribution.probability_bounds _ _).2
      exact done ▸ reached_mono step goal start le
    rw [expectedSteps_succ,full,ih,Rat.sub_self,Rat.add_zero]

/-- Earliest deadline meeting a probability threshold, or `none` if the
inclusive cap is too small. The goal may cease to hold after a visit. -/
def minimumDeadline (start : S) (rate : Rat) (cap : Nat) :=
  Threshold.findGrowing? (fun n => decide (rate ≤ reached step goal start n)) cap

theorem minimumDeadline_spec (start : S) (rate : Rat) (cap : Nat) :
    match minimumDeadline step goal start rate cap with
    | none => ∀ n, n ≤ cap → ¬ rate ≤ reached step goal start n
    | some n => rate ≤ reached step goal start n ∧ n ≤ cap ∧
        ∀ k, rate ≤ reached step goal start k → n ≤ k :=
  Threshold.findGrowing_spec _ (fun n => rate ≤ reached step goal start n) (by simp)
    (fun ok le => Rat.le_trans ok (reached_mono step goal start le)) cap

section Projection

variable {B : Type} [DecidableEq B] (project : S → B) (next : B → Distribution B)
  (target : B → Bool) (goalSame : ∀ s, goal s = target (project s))
  (commute : ∀ s, goal s = false → ∀ f : B → Rat,
    (step s).expectation (fun x => f (project x)) = (next (project s)).expectation f)

include goalSame commute

/-- Summarize the state while retaining the elapsed time. The summary must
identify the goal and agree on the next observation before success. After a
hit both runs stop, so their ordinary transitions may disagree there. -/
theorem runUntil_expectation_project (start : S) (deadline : Nat) (score : Nat × B → Rat) :
    (runUntil step goal start deadline).expectation (fun x => score (x.1, project x.2)) =
      (runUntil next target (project start) deadline).expectation score := by
  refine Distribution.expectation_evolve_project_certain (0,start) (tickUntil step goal)
    (fun x => (x.1, project x.2)) (tickUntil next target) ?_ deadline score
  intro x f
  cases h : goal x.2 with
  | true => simp [tickUntil, ← goalSame, h, Distribution.expectation_certain]
  | false =>
    simp only [tickUntil, ← goalSame, h, Bool.false_eq_true, ↓reduceIte, Distribution.expectation_map]
    exact commute x.2 h (fun b => f (x.1+1,b))

/-- Events on the stopping time and projected state have the same probability,
including timeouts and successful starts. -/
theorem runUntil_probability_project (start : S) (deadline : Nat) (event : Nat × B → Bool) :
    (runUntil step goal start deadline).probability (fun x => event (x.1, project x.2)) =
      (runUntil next target (project start) deadline).probability event :=
  runUntil_expectation_project step goal project next target goalSame commute start deadline
    (fun x => if event x then 1 else 0)

/-- The summary preserves the chance of at least one visit by the deadline. -/
theorem reached_project (start : S) (deadline : Nat) :
    reached step goal start deadline = reached next target (project start) deadline := by
  unfold reached
  simp only [goalSame]
  exact runUntil_probability_project step goal project next target goalSame commute start deadline
    (fun x => target x.2)

/-- The summary preserves the probability of first success at the specified step. -/
theorem atStep_project (start : S) (n : Nat) :
    atStep step goal start n = atStep next target (project start) n := by
  unfold atStep
  simp only [goalSame]
  exact runUntil_probability_project step goal project next target goalSame commute start n
    (fun x => x.1 == n && target x.2)

/-- The summary preserves the mean time to success or timeout. -/
theorem expectedSteps_project (start : S) (deadline : Nat) :
    expectedSteps step goal start deadline = expectedSteps next target (project start) deadline :=
  runUntil_expectation_project step goal project next target goalSame commute start deadline
    (fun x => x.1)

/-- Both searches return the same earliest qualifying deadline, including
`none` when no time through the cap qualifies. -/
theorem minimumDeadline_project (start : S) (rate : Rat) (cap : Nat) :
    minimumDeadline step goal start rate cap =
      minimumDeadline next target (project start) rate cap := by
  simp only [minimumDeadline, reached_project step goal project next target goalSame commute]

end Projection

-- The compiler can discard the elapsed time and the successful state when
-- the caller asks only for the probability of a visit.
private def pending (s : S) : Option S := if goal s then none else some s

private def advancePending : Option S → Distribution (Option S)
  | none => .certain none
  | some s => (step s).map (pending goal)

private def frontier (start : S) (n : Nat) :=
  (Distribution.certain (pending goal start)).evolve (advancePending step goal) n

private def visitRate (start : S) (n : Nat) :=
  (frontier step goal start n).probability Option.isNone

private theorem visitRate_eq (start : S) (n : Nat) :
    visitRate step goal start n = reached step goal start n := by
  have same := Distribution.expectation_evolve_project_certain (0,start)
    (tickUntil step goal) (fun x => pending goal x.2) (advancePending step goal)
    (by
      intro x f
      cases h : goal x.2 <;>
        simp [tickUntil, pending, h, advancePending, Distribution.expectation_map,
          Distribution.expectation_certain])
    n (fun x => if x.isNone then 1 else 0)
  have test (s : S) : (pending goal s).isNone = goal s := by
    cases h : goal s <;> simp [pending, h]
  simp only [test] at same
  exact same.symm

@[csimp] private theorem reached_fast : @reached = @visitRate := by
  funext S step goal inst start n
  exact (visitRate_eq step goal start n).symm

-- Keep the pending states at n and advance once to obtain both cumulative probabilities.
private def exactRate (start : S) : Nat → Rat
  | 0 => visitRate step goal start 0
  | n+1 =>
    let d := frontier step goal start n
    ((d.bind (advancePending step goal)).compact).probability Option.isNone -
      d.probability Option.isNone

@[csimp] private theorem atStep_fast : @atStep = @exactRate := by
  funext S step goal inst start n
  cases n with
  | zero => rw [atStep_zero,exactRate,visitRate_eq]
  | succ n =>
    rw [atStep_succ,← visitRate_eq,← visitRate_eq]
    rfl

-- The frontier is periodic from the checkpoint. A monotone cumulative
-- probability that returns to its old value is constant over the entire period.
private theorem reached_stable (start : S) (base n : Nat) (lt : base < n)
    (same : (frontier step goal start n).entries = (frontier step goal start base).entries)
    (i : Nat) (le : base ≤ i) :
    reached step goal start i = reached step goal start base := by
  have equal : frontier step goal start n = frontier step goal start base := by
    cases h : frontier step goal start n
    cases g : frontier step goal start base
    simpa only [h, g, Distribution.mk.injEq] using same
  have period : frontier step goal start i =
      frontier step goal start (base + (i-base) % (n-base)) := by
    have h := Distribution.evolve_add_of_periodic (.certain (pending goal start))
      (advancePending step goal) base (n-base) (i-base) (by omega)
      (by rw [Nat.add_sub_of_le (Nat.le_of_lt lt)]; exact same)
    rw [Nat.add_sub_of_le le] at h
    exact h
  apply Rat.le_antisymm _ (reached_mono step goal start le)
  have hi := Nat.mod_lt (i-base) (show 0 < n-base by omega)
  have bound := reached_mono step goal start
    (show base + (i-base) % (n-base) ≤ n by omega)
  simp only [← visitRate_eq, visitRate] at bound ⊢
  rwa [period, ← equal]

-- After a complete period each remaining step costs the same survival probability.
private theorem stable_cost (start : S) (n k : Nat)
    (stable : ∀ i, n ≤ i → reached step goal start i = reached step goal start n) :
    expectedSteps step goal start (n+k) =
      expectedSteps step goal start n + k * (1 - reached step goal start n) := by
  induction k with
  | zero => simp [Rat.zero_mul, Rat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, expectedSteps_succ, stable _ (by omega), ih, Rat.natCast_add,
      show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_assoc]

-- Keep a checkpoint of the pending states. A flat visit rate alone can precede a hit.
private def accumulate (checkpoint d : Distribution (Option S)) (distance window : Nat)
    (total : Rat) : Nat → Rat
  | 0 => total
  | k+1 =>
    let p := d.probability Option.isNone
    if p == 1 then total else
      let value := total + (1 - p)
      if k == 0 then value else
        let next := (d.bind (advancePending step goal)).compact
        if Distribution.Internal.sameRows next.entries checkpoint.entries then
          value + k * (1 - p)
        else if distance+1 == window then
          accumulate next next 0 (2*window) value k
        else accumulate checkpoint next (distance+1) window value k

private theorem accumulate_eq (start : S) (base n distance window k : Nat)
    (span : base + distance = n) :
    accumulate step goal (frontier step goal start base) (frontier step goal start n)
      distance window (expectedSteps step goal start n) k = expectedSteps step goal start (n+k) := by
  induction k generalizing base n distance window with
  | zero => rfl
  | succ k ih =>
    rw [accumulate]
    have rate : (frontier step goal start n).probability Option.isNone =
        reached step goal start n := visitRate_eq step goal start n
    simp only [rate,← expectedSteps_succ,beq_iff_eq]
    split
    · rename_i h
      exact (expectedSteps_of_reached step goal start (by omega) h).symm
    split
    · subst k; rfl
    rw [show n + (k+1) = n+1+k by omega]
    split
    · rename_i repeatRows
      have stable := reached_stable step goal start base (n+1) (by omega)
        ((Distribution.Internal.sameRows_iff _ _).mp repeatRows)
      rw [stable_cost step goal start (n+1) k (by
        intro i le
        rw [stable i (by omega),stable (n+1) (by omega)]),
        stable n (by omega), stable (n+1) (by omega)]
    · split
      · exact ih (n+1) (n+1) 0 (2*window) rfl
      · exact ih base (n+1) (distance+1) window (by omega)

private def meanSteps (start : S) (deadline : Nat) :=
  let d := Distribution.certain (pending goal start)
  accumulate step goal d d 0 1 0 deadline

@[csimp] private theorem expectedSteps_fast : @expectedSteps = @meanSteps := by
  funext S step goal inst start deadline
  have eq := accumulate_eq step goal start 0 0 0 1 deadline rfl
  rw [expectedSteps_zero,Nat.zero_add] at eq
  exact eq.symm

-- The search keeps one checkpoint. A repeated frontier means no later
-- deadline can meet a threshold that every earlier prefix missed.
private def scanDeadline (rate : Rat) (n : Nat) (checkpoint d : Distribution (Option S))
    (distance window : Nat) : Nat → Option Nat
  | 0 => if rate ≤ d.probability Option.isNone then some n else none
  | k+1 => if rate ≤ d.probability Option.isNone then some n else
      let next := (d.bind (advancePending step goal)).compact
      if Distribution.Internal.sameRows next.entries checkpoint.entries then none
      else if distance+1 == window then
        scanDeadline rate (n+1) next next 0 (2*window) k
      else scanDeadline rate (n+1) checkpoint next (distance+1) window k

private def firstDeadline (start : S) (rate : Rat) (cap : Nat) :=
  if 1 < rate then none else
    let initial := Distribution.certain (pending goal start)
    scanDeadline step goal rate 0 initial initial 0 1 cap

private theorem scanDeadline_eq (start : S) (rate : Rat) (cap n base distance window k : Nat)
    (total : n + k = cap) (pos : base + distance = n)
    (before : ∀ i, i < n → ¬ rate ≤ reached step goal start i) :
    scanDeadline step goal rate n (frontier step goal start base)
        (frontier step goal start n) distance window k =
      minimumDeadline step goal start rate cap := by
  have spec := minimumDeadline_spec step goal start rate cap
  induction k generalizing n base distance window with
  | zero =>
    rw [scanDeadline]
    change (if rate ≤ visitRate step goal start n then some n else none) = _
    rw [visitRate_eq]
    split at spec <;> rename_i h <;> rw [h]
    · rw [ite_eq_right (spec n (by omega))]
    · obtain ⟨ok,le,_⟩ := spec
      have eq := Nat.le_of_not_gt (fun lt => before _ lt ok)
      have same : n = _ := Nat.le_antisymm eq (by omega)
      rw [same, ite_eq_left ok]
  | succ k ih =>
    rw [scanDeadline]
    change (if rate ≤ visitRate step goal start n then some n else _) = _
    rw [visitRate_eq]
    split
    · rename_i ok
      split at spec <;> rename_i h <;> rw [h]
      · exact False.elim (spec n (by omega) ok)
      · exact congrArg some (Nat.le_antisymm
          (Nat.le_of_not_gt fun lt => before _ lt spec.1) (spec.2.2 n ok))
    · rename_i no
      have missed : ∀ i, i < n+1 → ¬ rate ≤ reached step goal start i := by
        intro i lt
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | h
        · exact no
        · exact before i h
      dsimp only
      split
      · rename_i cycle
        have same := (Distribution.Internal.sameRows_iff _ _).mp cycle
        split at spec <;> rename_i h <;> rw [h]
        · obtain ⟨ok,_,_⟩ := spec
          have late := Nat.le_of_not_gt (fun lt => missed _ lt ok)
          rw [reached_stable step goal start base (n+1) (by omega) same _ (by omega)] at ok
          exact False.elim (missed base (by omega) ok)
      · split
        · exact ih (n+1) (n+1) 0 (2*window) (by omega) rfl missed
        · exact ih (n+1) base (distance+1) window (by omega) (by omega) missed

@[csimp] private theorem minimumDeadline_fast : @minimumDeadline = @firstDeadline := by
  funext S step goal inst start rate cap
  unfold firstDeadline
  split
  · rename_i high
    have spec := minimumDeadline_spec step goal start rate cap
    split at spec <;> rename_i h <;> rw [h]
    · exact False.elim (Rat.not_le.mpr high (Rat.le_trans spec.1
        (Distribution.probability_bounds _ _).2))
  · exact (scanDeadline_eq step goal start rate cap 0 0 0 1 cap (by omega) rfl (by simp)).symm

end Gamelib.FirstHit
