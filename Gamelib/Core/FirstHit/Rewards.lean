import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Evolution
import Gamelib.Core.Probability.Indexed
import Gamelib.Core.Tickets.Count
import Gamelib.Core.FirstHit.Streak

/-! Record rewards and choose later tables from the current inventory. -/

namespace Gamelib.FirstHit.Streak
variable {A B : Type}

/-- A weighted reward table whose positive-weight entries all count as hits. -/
structure Guaranteed (hit : A → Bool) where
  table : Distribution A
  valid : table.entries.all (fun e => e.2 == 0 || hit e.1) = true

variable (hit : A → Bool)

/-- Check a guarantee once, keeping the original weights and ticket order. -/
def Guaranteed.check (d : Distribution A) : Option (Guaranteed hit) :=
  if h : d.entries.all (fun e => e.2 == 0 || hit e.1) then some ⟨d,h⟩ else none

theorem Guaranteed.check_iff (d : Distribution A) :
    (Guaranteed.check hit d).isSome ↔ ∀ e ∈ d.entries, 0 < e.2 → hit e.1 := by
  simp [Guaranteed.check,List.all_eq_true]
  grind

/-- The guarantee check accepts exactly the tables with hit probability one. -/
theorem Guaranteed.check_iff_probability (d : Distribution A) :
    (Guaranteed.check hit d).isSome ↔ d.probability hit = 1 :=
  (Guaranteed.check_iff hit d).trans (d.probability_eq_one_iff hit).symm

variable (tables : List (Distribution A)) (forced : Guaranteed hit)
  (record : B → A → B)

/-- Record every item, including misses. The reward history cannot change the
draw schedule. The current miss count selects the table. -/
def rewardStep (x : Streak × B) : Distribution (Streak × B) :=
  let table := tables[x.1.misses]?.getD forced.table
  table.map fun a => (x.1.next (hit a),record x.2 a)

private theorem forced_mean (score : Streak → Rat) (s : Streak) :
    forced.table.expectation (fun a =>
      score (s.next (hit a))) = score ⟨s.hits+1,0⟩ := by
  let c := score ⟨s.hits+1,0⟩
  have mean : forced.table.expectation (fun _ => c) = c := by
    simpa [Rat.add_zero,Distribution.expectation_zero] using
      forced.table.expectation_add_const c (fun _ => 0)
  refine Eq.trans ?_ mean
  unfold Distribution.expectation
  dsimp only
  congr 2
  apply List.map_congr_left
  intro e mem
  have good := List.all_eq_true.mp forced.valid e mem
  rcases Bool.or_eq_true_iff.mp good with zero | yes
  · simp [beq_iff_eq.mp zero,Rat.mul_zero]
  · simp [next,yes,c]

theorem rewardStep_expectation (x : Streak × B) (score : Streak → Rat) :
    (rewardStep hit tables forced record x).expectation (fun y => score y.1) =
      (step hit tables x.1).expectation score := by
  unfold rewardStep step
  cases h : tables[x.1.misses]? with
  | none =>
    simp only [Distribution.expectation_map,Option.getD_none,Distribution.expectation_certain]
    exact forced_mean hit forced score x.1
  | some d => simp [Distribution.expectation_map]

private def rewardStepCached (cache : Array (Distribution A)) (x : Streak × B) :=
  let table := (lookupFor tables cache x.1.misses).getD forced.table
  table.map fun a => (x.1.next (hit a),record x.2 a)

private theorem rewardStepCached_eq (misses draws : Nat) :
    rewardStepCached hit tables forced record (cacheFor tables misses draws) =
      rewardStep hit tables forced record := by
  funext x
  simp only [rewardStepCached, lookupFor_eq]
  rfl

variable [DecidableEq B]

/-- Continue from an observed pair of counters and inventory. Equal pairs
merge after each draw. -/
def advanceRewards (start : Streak × B) (draws : Nat) :=
  (Distribution.certain start).evolve (rewardStep hit tables forced record) draws

private def advanceRewardsCached (start : Streak × B) (draws : Nat) :=
  let cache := cacheFor tables start.1.misses draws
  (Distribution.certain start).evolve (rewardStepCached hit tables forced record cache) draws

@[csimp] private theorem advanceRewards_fast : @advanceRewards = @advanceRewardsCached := by
  funext A B hit tables forced record inst start draws
  simp only [advanceRewardsCached, rewardStepCached_eq, advanceRewards]

/-- Track new reward counts and a caller-defined inventory together.
Carry over misses up to the forced draw, as in `outcomes`. -/
def rewards (initial : B) (carry draws : Nat) :=
  advanceRewards hit tables forced record (⟨0,min carry tables.length⟩,initial) draws

/-- Continue a session using a hash table to merge equal counter and inventory pairs
after each draw. The distribution keeps the row order and weights of `advanceRewards`. -/
def advanceRewardsIndexed [Hashable B] (start : Streak × B) (draws : Nat) :=
  let cache := cacheFor tables start.1.misses draws
  (Distribution.certain start).evolveIndexed (rewardStepCached hit tables forced record cache) draws

@[simp] theorem advanceRewardsIndexed_eq [Hashable B] (start : Streak × B) (draws : Nat) :
    advanceRewardsIndexed hit tables forced record start draws =
      advanceRewards hit tables forced record start draws := by
  simp only [advanceRewardsIndexed, rewardStepCached_eq, Distribution.evolveIndexed_eq, advanceRewards]

/-- Start a session with carried misses and merge equal outcomes by hash table. -/
def rewardsIndexed [Hashable B] (initial : B) (carry draws : Nat) :=
  advanceRewardsIndexed hit tables forced record (⟨0,min carry tables.length⟩,initial) draws

@[simp] theorem rewardsIndexed_eq [Hashable B] (initial : B) (carry draws : Nat) :
    rewardsIndexed hit tables forced record initial carry draws =
      rewards hit tables forced record initial carry draws := by
  simp only [rewardsIndexed, advanceRewardsIndexed_eq, rewards]

/-- Ignoring the inventory gives the original counter model for every score,
even when the guaranteed table contains several different prizes. -/
theorem advanceRewards_expectation (start : Streak × B) (draws : Nat) (score : Streak → Rat) :
    (advanceRewards hit tables forced record start draws).expectation (fun y => score y.1) =
      (advance hit tables start.1 draws).expectation score :=
  Distribution.expectation_evolve_project_certain start (rewardStep hit tables forced record)
    Prod.fst (step hit tables) (rewardStep_expectation hit tables forced record) draws score

theorem rewards_probability (initial : B) (carry draws : Nat) (event : Streak → Bool) :
    (rewards hit tables forced record initial carry draws).probability (fun y => event y.1) =
      (outcomes hit tables carry draws).probability event :=
  advanceRewards_expectation hit tables forced record (⟨0,min carry tables.length⟩,initial)
    draws (fun s => if event s then 1 else 0)

variable {C : Type} [DecidableEq C]

/-- A smaller inventory gives the same expected score when it can record each item
directly. Both models retain the hit count and consecutive misses. -/
theorem rewards_expectation_project (project : B → C) (reduced : C → A → C)
    (recordSame : ∀ b a, project (record b a) = reduced (project b) a)
    (initial : B) (carry draws : Nat) (score : Streak × C → Rat) :
    (rewards hit tables forced record initial carry draws).expectation
        (fun x => score (x.1,project x.2)) =
      (rewards hit tables forced reduced (project initial) carry draws).expectation score := by
  refine Distribution.expectation_evolve_project_certain
    (Streak.mk 0 (min carry tables.length),initial) (rewardStep hit tables forced record)
    (fun x => (x.1,project x.2)) (rewardStep hit tables forced reduced) ?_ draws score
  intro x f
  simp only [rewardStep, Distribution.expectation_map, recordSame]

/-- Compute event probabilities from counters and a projected inventory. -/
theorem rewards_probability_project (project : B → C) (reduced : C → A → C)
    (recordSame : ∀ b a, project (record b a) = reduced (project b) a)
    (initial : B) (carry draws : Nat) (event : Streak × C → Bool) :
    (rewards hit tables forced record initial carry draws).probability
        (fun x => event (x.1,project x.2)) =
      (rewards hit tables forced reduced (project initial) carry draws).probability event :=
  rewards_expectation_project hit tables forced record project reduced recordSame initial carry draws
    (fun x => if event x then 1 else 0)

/-- Splitting a draw sequence at a session boundary preserves the joint
distribution, including correlations between the inventory and counters. -/
theorem advanceRewards_add (start : Streak × B) (a b : Nat) :
    advanceRewards hit tables forced record start (a+b) =
      (advanceRewards hit tables forced record start a).evolve
        (rewardStep hit tables forced record) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [advanceRewards,Distribution.evolve,Nat.add_succ,Nat.repeat.eq_2] at ih ⊢
    rw [ih]

/-- Prove an inventory invariant by checking how the recorder handles one
item. The induction step may depend on the draw index and both counters. -/
theorem rewards_preserves (initial : B) (carry draws : Nat)
    (inv : Nat → Streak → B → Prop)
    (base : inv 0 ⟨0,min carry tables.length⟩ initial)
    (next : ∀ n s b, inv n s b → ∀ a,
      inv (n+1) (if hit a then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩) (record b a)) :
    ∀ x ∈ (rewards hit tables forced record initial carry draws).entries.map Prod.fst,
      inv draws x.1 x.2 := by
  refine Distribution.evolve_preserves (Distribution.certain (Streak.mk 0 (min carry tables.length),initial))
    (rewardStep hit tables forced record) (fun n x => inv n x.1 x.2) ?_ ?_ draws
  · simp [Distribution.certain,base]
  · intro n x hx y hy
    simp only [rewardStep,Distribution.map,List.map_map,List.mem_map,Function.comp_def] at hy
    obtain ⟨⟨a,_⟩,_,rfl⟩ := hy
    exact next n x.1 x.2 hx a

/-- Choose ordinary and guaranteed tables from the current inventory.
The miss limit stays fixed even when the inventory changes. -/
structure RewardPolicy (hit : A → Bool) (B : Type) where
  limit : Nat
  ordinary : B → Fin limit → Distribution A
  forced : B → Guaranteed hit
  record : B → A → B

namespace RewardPolicy
variable {hit : A → Bool} (p : RewardPolicy hit B)

/-- Select the table before updating the inventory. -/
def table (s : Streak) (b : B) : Distribution A :=
  if h : s.misses < p.limit then p.ordinary b ⟨s.misses,h⟩ else (p.forced b).table

private theorem mass (xs : List (A × Nat)) :
    ((xs.filter (fun e => 0 < e.2)).map Prod.snd).sum = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih => obtain ⟨a,w⟩ := e; cases w <;> simp_all [List.filter]

/-- Drop zero-weight rows so invariants only need to cover possible items. -/
def step (x : Streak × B) : Distribution (Streak × B) :=
  let d := p.table x.1 x.2
  let live : Distribution A := ⟨d.entries.filter (fun e => 0 < e.2),by rw [mass]; exact d.positive⟩
  live.map fun a =>
    (x.1.next (hit a),p.record x.2 a)


/-- Count new hits from an initial inventory and a capped miss count. -/
def outcomes (initial : B) (carry draws : Nat) :=
  (Distribution.certain (Streak.mk 0 (min carry p.limit),initial)).evolve p.step draws

/-- Choose tables from the inventory and merge equal outcomes by hash table after each draw. -/
def outcomesIndexed [Hashable B] (initial : B) (carry draws : Nat) :=
  (Distribution.certain (Streak.mk 0 (min carry p.limit),initial)).evolveIndexed p.step draws

@[simp] theorem outcomesIndexed_eq [Hashable B] (initial : B) (carry draws : Nat) :
    p.outcomesIndexed initial carry draws = p.outcomes initial carry draws := by
  simp only [outcomesIndexed, Distribution.evolveIndexed_eq, outcomes]

/-- Project the inventory when both policies choose the same table and recording
commutes with projection. Each policy caps carried misses at its own limit, so
the initial counters must agree even when the session has no draws. -/
theorem outcomes_expectation_project (q : RewardPolicy hit C) (project : B → C)
    (tablesSame : ∀ s b, p.table s b = q.table s (project b))
    (recordSame : ∀ b a, project (p.record b a) = q.record (project b) a)
    (initial : B) (carry draws : Nat) (cap : min carry p.limit = min carry q.limit)
    (score : Streak × C → Rat) :
    (p.outcomes initial carry draws).expectation (fun x => score (x.1,project x.2)) =
      (q.outcomes (project initial) carry draws).expectation score := by
  unfold outcomes
  rw [cap]
  refine Distribution.expectation_evolve_project_certain
    (Streak.mk 0 (min carry q.limit),initial) p.step
    (fun x => (x.1,project x.2)) q.step ?_ draws score
  intro x f
  simp only [step, Distribution.expectation_map, tablesSame, recordSame]

/-- A policy on the projected inventory preserves events on that inventory and both counters. -/
theorem outcomes_probability_project (q : RewardPolicy hit C) (project : B → C)
    (tablesSame : ∀ s b, p.table s b = q.table s (project b))
    (recordSame : ∀ b a, project (p.record b a) = q.record (project b) a)
    (initial : B) (carry draws : Nat) (cap : min carry p.limit = min carry q.limit)
    (event : Streak × C → Bool) :
    (p.outcomes initial carry draws).probability (fun x => event (x.1,project x.2)) =
      (q.outcomes (project initial) carry draws).probability event :=
  p.outcomes_expectation_project q project tablesSame recordSame initial carry draws cap
    (fun x => if event x then 1 else 0)

/-- Check an invariant on the positive-weight rows of each selected table. -/
theorem preserves (initial : B) (carry draws : Nat) (inv : Nat → Streak → B → Prop)
    (base : inv 0 ⟨0,min carry p.limit⟩ initial)
    (next : ∀ n s b, inv n s b → ∀ a w, (a,w) ∈ (p.table s b).entries → 0 < w →
      inv (n+1) (if hit a then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩) (p.record b a)) :
    ∀ x ∈ (p.outcomes initial carry draws).entries.map Prod.fst, inv draws x.1 x.2 := by
  refine Distribution.evolve_preserves (Distribution.certain (Streak.mk 0 (min carry p.limit),initial))
    p.step (fun n x => inv n x.1 x.2) ?_ ?_ draws
  · simp [Distribution.certain,base]
  · intro n x hx y hy
    simp only [step,Distribution.map,List.map_map,List.mem_map,Function.comp_def,
      List.mem_filter,decide_eq_true_eq] at hy
    obtain ⟨⟨a,w⟩,⟨mem,pos⟩,rfl⟩ := hy
    exact next n x.1 x.2 hx a w mem pos

/-- Changing the odds cannot postpone the forced draw. -/
theorem outcomes_bounds (initial : B) (carry draws : Nat) {x : Streak × B}
    (mem : x ∈ (p.outcomes initial carry draws).entries.map Prod.fst) :
    x.1.hits ≤ draws ∧ x.1.misses ≤ p.limit ∧
      min carry p.limit + draws ≤ x.1.hits * (p.limit+1) + x.1.misses := by
  refine p.preserves initial carry draws (fun n s _ => s.hits ≤ n ∧ s.misses ≤ p.limit ∧
    min carry p.limit + n ≤ s.hits * (p.limit+1) + s.misses) ?_ ?_ x mem
  · simp [Nat.min_le_right]
  · intro n s b ih a w row pos
    split
    · simp only [Nat.succ_mul]; omega
    · have lt : s.misses < p.limit := by
        apply Decidable.byContradiction
        intro due
        rw [table,dite_eq_right due] at row
        have ok := List.all_eq_true.mp (p.forced b).valid (a,w) row
        simp [Nat.ne_of_gt pos] at ok
        contradiction
      simp only
      omega

/-- A worst-case budget for any inventory-dependent tables. -/
theorem chance_one (initial : B) (carry draws target : Nat)
    (due : target * (p.limit+1) ≤ min carry p.limit + draws) :
    (p.outcomes initial carry draws).probability (fun x => target ≤ x.1.hits) = 1 := by
  apply Distribution.probability_eq_one_of_all
  intro x mem
  have h := p.outcomes_bounds initial carry draws mem
  simp only [decide_eq_true_eq]
  by_cases lt : x.1.hits < target
  · have le := Nat.mul_le_mul_right (p.limit+1) lt
    rw [Nat.succ_mul] at le
    omega
  · omega

end RewardPolicy

end Gamelib.FirstHit.Streak
