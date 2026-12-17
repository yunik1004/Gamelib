import Gamelib.Core.Probability.Indexed
import Gamelib.Core.FirstHit.Schedule
import Gamelib.Core.FirstHit.Reach
import Gamelib.Core.Probability.Expectation
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Compact
import Gamelib.Core.Probability.Evolution
import Gamelib.Core.Tickets.Count
import Gamelib.Core.Threshold.Basic

/-! Count repeated hits under a schedule that resets after each success. -/

namespace Gamelib.FirstHit

/-- Total rewards earned and consecutive misses since the last reward. -/
structure Streak where
  hits : Nat
  misses : Nat
  deriving Repr, DecidableEq, Hashable

namespace Streak
variable {A : Type} (hit : A → Bool) (tables : List (Distribution A))

/-- A hit resets consecutive misses. A miss leaves the hit count unchanged. -/
def next (s : Streak) (success : Bool) : Streak :=
  if success then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩

/-- Index the next draw by consecutive misses. A hit restarts the schedule.
Exhausting the tables guarantees a hit on the following draw. -/
def step (s : Streak) : Distribution Streak :=
  match tables[s.misses]? with
  | none => .certain ⟨s.hits+1,0⟩
  | some d => d.map fun a => s.next (hit a)

theorem step_forced (s : Streak) (due : tables.length ≤ s.misses) :
    step hit tables s = .certain ⟨s.hits+1,0⟩ := by
  simp [step,List.getElem?_eq_none due]

/-- Continue an existing session, retaining both counters. -/
def advance (s : Streak) (draws : Nat) :=
  (Distribution.certain s).evolve (step hit tables) draws

/-- Cache the tables reachable in a session. A single draw needs no cache. -/
def cacheFor {α : Type} (xs : List α) (misses draws : Nat) : Array α :=
  if draws ≤ 1 then #[] else (xs.take (misses + draws)).toArray

/-- Look up a table in the cached prefix or fall back to the original list. -/
def lookupFor {α : Type} (xs : List α) (cache : Array α) (i : Nat) : Option α :=
  if h : i < cache.size then some cache[i] else xs[i]?

theorem lookupFor_eq {α : Type} (xs : List α) (misses draws : Nat) :
    lookupFor xs (cacheFor xs misses draws) = fun i => xs[i]? := by
  funext i
  simp only [cacheFor, lookupFor]
  split
  · simp
  · split
    · rename_i h
      simp at h
      simp [List.getElem?_eq_getElem (show i < xs.length by omega)]
    · rfl

private def advanceCached (s : Streak) (draws : Nat) :=
  let cache := cacheFor tables s.misses draws
  Distribution.Internal.evolveWith Distribution.Internal.compactAuto
    Distribution.Internal.compactAuto_eq (Distribution.certain s) (fun t =>
    match lookupFor tables cache t.misses with
    | none => .certain ⟨t.hits+1,0⟩
    | some d => d.map fun a => t.next (hit a)) draws

@[csimp] private theorem advance_fast : @advance = @advanceCached := by
  funext A hit tables s draws
  simp only [advanceCached, lookupFor_eq, Distribution.Internal.evolveWith_eq]
  rfl

/-- Start counting new rewards with the supplied number of preceding misses.
A counter beyond the last table is already due for a reward. -/
def outcomes (carry draws : Nat) := advance hit tables ⟨0,min carry tables.length⟩ draws

theorem advance_add (s : Streak) (a b : Nat) :
    advance hit tables s (a+b) = (advance hit tables s a).evolve (step hit tables) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [advance,Distribution.evolve,Nat.add_succ,Nat.repeat.eq_2] at ih ⊢
    rw [ih]

theorem step_cases (s : Streak) {t : Streak}
    (mem : t ∈ (step hit tables s).entries.map Prod.fst) :
    t = ⟨s.hits+1,0⟩ ∨ (s.misses < tables.length ∧ t = ⟨s.hits,s.misses+1⟩) := by
  cases h : tables[s.misses]? with
  | none => simp [step,h,Distribution.certain] at mem; exact .inl mem
  | some d =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp only [step,h,Distribution.map,List.map_map,List.mem_map,Function.comp_def] at mem
    obtain ⟨⟨a,w⟩,_,eq⟩ := mem
    cases ha : hit a <;> simp [next,ha] at eq <;> grind

/-- Every possible result respects the reward cap and the maximum gap.
The final inequality accounts for the unfinished cycle as well. -/
theorem outcomes_bounds (carry draws : Nat) {t : Streak}
    (mem : t ∈ (outcomes hit tables carry draws).entries.map Prod.fst) :
    t.hits ≤ draws ∧ t.misses ≤ tables.length ∧
      min carry tables.length + draws ≤ t.hits * (tables.length+1) + t.misses := by
  apply Distribution.evolve_preserves (Distribution.certain (Streak.mk 0 (min carry tables.length)))
    (step hit tables) (fun n u => u.hits ≤ n ∧ u.misses ≤ tables.length ∧
      min carry tables.length + n ≤ u.hits * (tables.length+1) + u.misses) _ _ draws t mem
  · intro x hx
    simp [Distribution.certain] at hx
    subst x
    simp [Nat.min_le_right]
  · intro n x hx y hy
    rcases step_cases hit tables x hy with rfl | ⟨lt,rfl⟩
    · simp only [Nat.succ_mul]
      omega
    · simp only
      omega

/-- Probability of collecting at least the requested number of new rewards. -/
def chance (carry draws target : Nat) : Rat :=
  (outcomes hit tables carry draws).probability (fun s => target ≤ s.hits)

/-- The forced draws alone suffice at this bound. Tables with certain hits
can meet the same target earlier. -/
theorem chance_one (carry draws target : Nat)
    (due : target * (tables.length+1) ≤ min carry tables.length + draws) :
    chance hit tables carry draws target = 1 := by
  apply Distribution.probability_eq_one_of_all
  intro t mem
  have h := outcomes_bounds hit tables carry draws mem
  simp only [decide_eq_true_eq]
  by_cases lt : t.hits < target
  · have le := Nat.mul_le_mul_right (tables.length+1) lt
    rw [Nat.succ_mul] at le
    omega
  · omega

/-- A draw awards at most one hit, even when the first draw is forced. -/
theorem chance_zero (carry draws target : Nat) (short : draws < target) :
    chance hit tables carry draws target = 0 := by
  apply (Distribution.probability_eq_zero_iff _ _).mpr
  intro e mem _
  have bound := (outcomes_bounds hit tables carry draws
    (t := e.1) (List.mem_map_of_mem mem)).1
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_le_of_lt bound short))

private theorem firstReward (d : Distribution A) (p : Rat) :
    d.expectation (fun a => if hit a then 1 else p) =
      1 - d.probability (fun a => !hit a) * (1 - p) := by
  have eq : d.expectation (fun a => if hit a then 1 else p) =
      d.probability hit + p * d.probability (fun a => !hit a) := by
    rw [Distribution.probability,Distribution.probability,← Distribution.expectation_mul_const,
      ← Distribution.expectation_add]
    apply congrArg d.expectation
    funext a
    cases hit a <;> simp [Rat.zero_add,Rat.add_zero]
  rw [eq]
  have := d.probability_add_complement hit
  grind

private theorem won (n : Nat) :
    reached (step hit tables) (fun s => 0 < s.hits) ⟨1,0⟩ n = 1 := by
  cases n <;> simp [reached_zero,reached_succ]

private theorem nextReward (carry n : Nat) (lt : carry < tables.length) :
    reached (step hit tables) (fun s => 0 < s.hits) ⟨0,carry⟩ (n+1) =
      1 - tables[carry].probability (fun a => !hit a) *
        (1 - reached (step hit tables) (fun s => 0 < s.hits) ⟨0,carry+1⟩ n) := by
  rw [reached_succ,← firstReward]
  simp [step,List.getElem?_eq_getElem lt,Distribution.expectation_map]
  apply congrArg (tables[carry]).expectation
  funext a
  cases hit a <;> simp [next,won]

/-- Until the remaining tables run out, a streak's first reward has the same
cumulative probability as the finite schedule after dropping carried misses. -/
theorem reached_eq_probabilityBy (carry n : Nat) (le : n ≤ (tables.drop carry).length) :
    reached (step hit tables) (fun s => 0 < s.hits) ⟨0,carry⟩ n =
      probabilityBy hit (tables.drop carry) n := by
  induction n generalizing carry with
  | zero => simp [reached_zero,probabilityBy,Rat.div_def,Rat.zero_mul]
  | succ n ih =>
    simp only [List.length_drop] at le
    have lt : carry < tables.length := by omega
    rw [nextReward hit tables carry n lt,ih (carry+1) (by simp; omega),List.drop_eq_getElem_cons lt]
    have := probabilityBy_miss_cons hit tables[carry] (tables.drop (carry+1)) n
    grind

/-- After the remaining tables, the next draw forces a reward. This includes a
session that starts with the entire schedule already exhausted. -/
theorem reached_after_schedule (carry n : Nat) (late : (tables.drop carry).length < n) :
    reached (step hit tables) (fun s => 0 < s.hits) ⟨0,carry⟩ n = 1 := by
  induction n generalizing carry with
  | zero => omega
  | succ n ih =>
    simp only [List.length_drop] at late
    by_cases lt : carry < tables.length
    · rw [nextReward hit tables carry n lt,ih (carry+1) (by simp; omega)]
      rw [Rat.sub_self,Rat.mul_zero]
      grind
    · rw [reached_succ]
      simp [step_forced hit tables ⟨0,carry⟩ (Nat.le_of_not_lt lt),Distribution.expectation_certain,won]

/-- The reward count never decreases. Checking it after n draws gives the
same probability as stopping when the target is first reached. -/
theorem chance_eq_reached (carry n target : Nat) :
    chance hit tables carry n target =
      reached (step hit tables) (fun s => target ≤ s.hits) ⟨0,min carry tables.length⟩ n := by
  symm
  apply reached_eq_evolve
  intro s ok t w entry _
  have mem : t ∈ (step hit tables s).entries.map Prod.fst := List.mem_map_of_mem entry
  rcases step_cases hit tables s mem with rfl | ⟨_,rfl⟩ <;> simp_all <;> omega

/-- The first reward follows the finite schedule up to its last table.
The next draw is guaranteed, including when no tables remain. -/
theorem chance_first (carry n : Nat) :
    chance hit tables carry n 1 =
      if n ≤ (tables.drop carry).length then probabilityBy hit (tables.drop carry) n else 1 := by
  rw [chance_eq_reached]
  have drop : tables.drop (min carry tables.length) = tables.drop carry := by
    by_cases h : carry ≤ tables.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]
  split
  · rename_i h
    have eq := reached_eq_probabilityBy hit tables (min carry tables.length) n (by rwa [drop])
    rwa [drop] at eq
  · rename_i h
    exact reached_after_schedule hit tables _ n (by rw [drop]; omega)

private def chanceBounded (carry draws target : Nat) : Rat :=
  if draws < target then 0
  else if target = 0 then 1
  else if target = 1 then
    let rest := tables.drop carry
    if draws ≤ rest.length then probabilityBy hit rest draws else 1
  else
    let limit := tables.length
    if target * (limit+1) ≤ min carry limit + draws then 1
    else (advance hit tables ⟨0,min carry limit⟩ draws).probability (fun s => target ≤ s.hits)

@[csimp] private theorem chance_fast : @chance = @chanceBounded := by
  funext A hit tables carry draws target
  unfold chanceBounded
  split
  · exact chance_zero hit tables carry draws target ‹_›
  split
  · subst target
    exact chance_one hit tables carry draws 0 (by simp)
  split
  · subst target
    exact chance_first hit tables carry draws
  dsimp only
  split
  · exact chance_one hit tables carry draws target ‹_›
  · rfl

theorem chance_mono (carry target : Nat) {a b : Nat} (le : a ≤ b) :
    chance hit tables carry a target ≤ chance hit tables carry b target := by
  induction le with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    apply Rat.le_trans ih
    let d := outcomes hit tables carry n
    change d.probability _ ≤ ((d.bind (step hit tables)).compact).probability _
    rw [Distribution.probability_compact,Distribution.probability_bind]
    apply Distribution.expectation_mono
    intro x _
    dsimp only
    split
    · rename_i enough
      suffices eq : (step hit tables x).probability (fun s => target ≤ s.hits) = 1 by
        rw [eq]
        exact Rat.le_refl
      apply Distribution.probability_eq_one_of_all
      intro y hy
      rcases step_cases hit tables x hy with rfl | ⟨_,rfl⟩ <;> simp_all <;> omega
    · exact (Distribution.probability_bounds _ _).1

/-- Least draw count reaching the requested chance of at least `target`
new rewards. The forced draws give a finite search bound. -/
def minimumDraws (carry target : Nat) (rate : Rat) : Option Nat :=
  if 1 < rate then none else
    Threshold.find? (fun n => decide (rate ≤ chance hit tables carry n target))
      (target * (tables.length+1) - min carry tables.length)

theorem minimumDraws_spec (carry target : Nat) (rate : Rat) :
    match minimumDraws hit tables carry target rate with
    | none => 1 < rate
    | some n => rate ≤ chance hit tables carry n target ∧
        ∀ k, rate ≤ chance hit tables carry k target → n ≤ k := by
  unfold minimumDraws
  by_cases possible : 1 < rate
  · simp [possible]
  rw [ite_eq_right possible]
  let limit := target * (tables.length+1) - min carry tables.length
  have spec := Threshold.find_spec (fun n => decide (rate ≤ chance hit tables carry n target))
    (fun n => rate ≤ chance hit tables carry n target) (by simp)
    (fun ok le => Rat.le_trans ok (chance_mono hit tables carry target le)) limit
  unfold limit at spec
  split <;> rename_i h <;> rw [h] at spec
  · have one := chance_one hit tables carry limit target (by unfold limit; omega)
    exact False.elim (spec limit (Nat.le_refl _) (by rw [one]; exact Rat.not_lt.mp possible))
  · exact ⟨spec.1,spec.2.2⟩

end Streak
end Gamelib.FirstHit
