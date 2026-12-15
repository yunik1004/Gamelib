import Gamelib.Simulation.AttemptPlan
import Gamelib.Simulation.Policy

namespace Gamelib

/-- Available actions depend on the current state. Each action has a price and a
weighted table of successor states. Earlier actions win positive ties. -/
structure AttemptMenu (S A : Type) where
  goal : S → Bool
  actions : S → List A
  draw : S → A → FirstHit.Attempt S

namespace AttemptMenu
variable {S A : Type} (menu : AttemptMenu S A)

private def pick (score : A → Rat) : List A → PolicyValue A
  | [] => ⟨none,0⟩
  | a :: rest =>
    let best := pick score rest
    let v := score a
    if 0 < v ∧ best.value ≤ v then ⟨some a,v⟩ else best

private theorem pick_spec (score : A → Rat) (options : List A) :
    let best := pick score options
    0 ≤ best.value ∧ (∀ a ∈ options, score a ≤ best.value) ∧
      match best.choice with
      | none => best.value = 0
      | some a => a ∈ options ∧ 0 < score a ∧ best.value = score a := by
  induction options with
  | nil => exact ⟨Rat.le_refl,by simp,rfl⟩
  | cons a rest ih =>
    obtain ⟨pos,bound,chosen⟩ := ih
    rw [pick]
    dsimp only
    split
    · rename_i h
      refine ⟨Rat.le_of_lt h.1,?_,by simp [h.1]⟩
      intro b mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact Rat.le_refl
      · exact Rat.le_trans (bound b m) h.2
    · rename_i h
      refine ⟨pos,?_,?_⟩
      · intro b mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact Rat.not_lt.mp fun lt => h ⟨Rat.not_le.mp (fun le => Rat.not_lt.mpr (Rat.le_trans le pos) lt),Rat.le_of_lt lt⟩
        · exact bound b m
      · cases eq : (pick score rest).choice <;> rw [eq] at chosen
        · exact chosen
        · exact ⟨List.mem_cons_of_mem _ chosen.1,chosen.2⟩

private def rate (s : S) (budget : Nat) (future : S → Nat → Rat) (a : A) : Rat :=
  let step := menu.draw s a
  if step.cost ≤ budget then step.table.expectation (fun t => future t (budget-step.cost))
  else 0

/-- Maximize success within the remaining budget and attempts. Stop at a goal,
at the horizon or when every available choice has zero chance of success. -/
def best (s : S) (budget : Nat) : Nat → PolicyValue A
  | 0 => ⟨none,if menu.goal s then 1 else 0⟩
  | n+1 =>
    if menu.goal s then ⟨none,1⟩
    else pick (menu.rate s budget fun t b => (best t b n).value) (menu.actions s)

/-- Recompute the decision after every draw, using the remaining resources. -/
def policy : AttemptPolicy S where
  goal := menu.goal
  choose s b n := (menu.best s b n).choice.map (menu.draw s)

/-- A policy may stop or select a listed draw at each decision. -/
def Allows (p : AttemptPolicy S) : Prop :=
  p.goal = menu.goal ∧ ∀ s b n step, p.choose s b n = some step →
    ∃ a ∈ menu.actions s, menu.draw s a = step

theorem best_choice {s : S} {budget n : Nat} {a : A}
    (hit : (menu.best s budget n).choice = some a) :
    a ∈ menu.actions s ∧ (menu.draw s a).cost ≤ budget := by
  cases n with
  | zero => simp [best] at hit
  | succ n =>
    rw [best] at hit
    split at hit
    · cases hit
    · have spec := (pick_spec (menu.rate s budget fun t b => (menu.best t b n).value)
        (menu.actions s)).2.2
      rw [hit] at spec
      refine ⟨spec.1,?_⟩
      have pos := spec.2.1
      simp only [rate] at pos
      split at pos
      · assumption
      · exact False.elim (Rat.not_lt.mpr Rat.le_refl pos)

theorem allows_policy : menu.Allows menu.policy := by
  refine ⟨rfl,?_⟩
  intro s b n step hit
  obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨a,(menu.best_choice h).1,eq⟩

variable [DecidableEq S]

theorem policy_successChance (s : S) (budget n : Nat) :
    menu.policy.successChance s budget n = (menu.best s budget n).value := by
  induction n generalizing s budget with
  | zero => rw [AttemptPolicy.successChance_zero,best]; rfl
  | succ n ih =>
    rw [AttemptPolicy.successChance_step]
    simp only [ih]
    simp only [policy,best]
    split
    · rfl
    · let score := menu.rate s budget fun t b => (menu.best t b n).value
      have spec := (pick_spec score (menu.actions s)).2.2
      cases eq : (pick score (menu.actions s)).choice <;> rw [eq] at spec
      · exact spec.symm
      · exact spec.2.2.symm

/-- No policy using the listed draws achieves a higher success probability. -/
theorem best_optimal {p : AttemptPolicy S} (legal : menu.Allows p) (s : S) (budget n : Nat) :
    p.successChance s budget n ≤ (menu.best s budget n).value := by
  induction n generalizing s budget with
  | zero => rw [AttemptPolicy.successChance_zero,best,legal.1]; exact Rat.le_refl
  | succ n ih =>
    rw [AttemptPolicy.successChance_step,best,legal.1]
    split
    · exact Rat.le_refl
    · have spec := pick_spec (menu.rate s budget fun t b => (menu.best t b n).value)
        (menu.actions s)
      cases h : p.choose s budget (n+1) with
      | none => exact spec.1
      | some step =>
        obtain ⟨a,mem,rfl⟩ := legal.2 _ _ _ _ h
        dsimp only
        split
        · rename_i enough
          apply Rat.le_trans _ (spec.2.1 a mem)
          simp only [rate,ite_eq_left enough]
          apply Distribution.expectation_mono
          exact fun t _ => ih t _
        · exact spec.1

omit [DecidableEq S] in
/-- Increasing the budget or the attempt limit preserves attainable success. -/
theorem best_mono_resources (s : S) {lo hi n m : Nat} (le : lo ≤ hi) (time : n ≤ m) :
    (menu.best s lo n).value ≤ (menu.best s hi m).value := by
  induction n generalizing s lo hi m with
  | zero =>
    cases m with
    | zero => rw [best,best]; exact Rat.le_refl
    | succ m =>
      rw [best,best]
      split
      · exact Rat.le_refl
      · exact (pick_spec _ _).1
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [best,best]
      split
      · exact Rat.le_refl
      · let future := fun t b => (menu.best t b n).value
        have lower := (pick_spec (menu.rate s lo future) (menu.actions s)).2.2
        have upper := pick_spec (menu.rate s hi fun t b => (menu.best t b m).value) (menu.actions s)
        cases eq : (pick (menu.rate s lo future) (menu.actions s)).choice <;> rw [eq] at lower
        · change (pick (menu.rate s lo future) (menu.actions s)).value ≤ _
          rw [lower]
          exact upper.1
        · rename_i a
          apply Rat.le_trans _ (upper.2.1 a lower.1)
          change (pick (menu.rate s lo future) (menu.actions s)).value ≤ _
          rw [lower.2.2]
          have affordable : (menu.draw s a).cost ≤ lo := by
            have pos := lower.2.1
            simp only [rate] at pos
            split at pos
            · assumption
            · exact False.elim (Rat.not_lt.mpr Rat.le_refl pos)
          simp only [rate,ite_eq_left affordable,ite_eq_left (Nat.le_trans affordable le)]
          apply Distribution.expectation_mono
          exact fun t _ => ih t (Nat.sub_le_sub_right le _) (Nat.le_of_succ_le_succ time)

omit [DecidableEq S] in
/-- Extra funds preserve all previously affordable choices. -/
theorem best_mono (s : S) {lo hi : Nat} (le : lo ≤ hi) (n : Nat) :
    (menu.best s lo n).value ≤ (menu.best s hi n).value :=
  menu.best_mono_resources s le (Nat.le_refl _)

omit [DecidableEq S] in
/-- Search the inclusive budget range using optimal decisions at each balance. -/
def minimumBudget (start : S) (limit cap : Nat) (target : Rat) : Option Nat :=
  Threshold.find? (fun b => decide (target ≤ (menu.best start b limit).value)) cap

theorem minimumBudget_spec (start : S) (limit cap : Nat) (target : Rat) :
    match menu.minimumBudget start limit cap target with
    | none => ∀ b, b ≤ cap → ∀ p, menu.Allows p → ¬target ≤ p.successChance start b limit
    | some b => b ≤ cap ∧ target ≤ menu.policy.successChance start b limit ∧
        ∀ k p, menu.Allows p → target ≤ p.successChance start k limit → b ≤ k := by
  have spec := Threshold.find_spec (fun b => decide (target ≤ (menu.best start b limit).value))
    (fun b => target ≤ (menu.best start b limit).value) (by simp)
    (fun ok le => Rat.le_trans ok (menu.best_mono start le limit)) cap
  unfold minimumBudget
  split <;> rename_i h <;> rw [h] at spec
  · exact fun b le p legal ok => spec b le (Rat.le_trans ok (menu.best_optimal legal start b limit))
  · rw [menu.policy_successChance]
    exact ⟨spec.2.1,spec.1,fun k p legal ok =>
      spec.2.2 k (Rat.le_trans ok (menu.best_optimal legal start k limit))⟩

section Cache
variable [Hashable S]

private def children (s : S) (budget : Nat) : List (S × Nat) :=
  (menu.actions s).flatMap fun a =>
    let step := menu.draw s a
    if step.cost ≤ budget then
      step.table.entries.filterMap fun e => if e.2 == 0 then none else some (e.1,budget-step.cost)
    else []

/-- A finite-horizon decision rule. The step receives the values with one fewer
attempt. The direct function also handles goals and the zero-attempt case. -/
structure Recurrence (menu : AttemptMenu S A) (V : Type) where
  direct : S → Nat → Nat → V
  step : S → Nat → Nat → (S → Nat → V) → V
  step_eq : ∀ s b n, ¬menu.goal s →
    direct s b (n+1) = step s b n (fun t c => direct t c n)

namespace Recurrence
variable {menu : AttemptMenu S A} {V : Type} (rule : Recurrence menu V)

private abbrev Table (S V : Type) [DecidableEq S] [Hashable S] :=
  Std.HashMap (S × Nat × Nat) V

private def Accurate (table : Table S V) :=
  ∀ s b n v, table[(s,b,n)]? = some v → v = rule.direct s b n

private def lookup (table : Table S V) (s : S) (b n : Nat) : V :=
  match table[(s,b,n)]? with
  | some result => result
  | none => rule.direct s b n

private theorem lookup_eq {table : Table S V} (ok : rule.Accurate table) :
    rule.lookup table = rule.direct := by
  funext s b n
  unfold lookup
  split
  · exact ok s b n _ (by assumption)
  · rfl

private theorem Accurate.add {rule : Recurrence menu V} {table : Table S V}
    (ok : rule.Accurate table) (s : S) (b n : Nat) :
    rule.Accurate (table.insert (s,b,n) (rule.direct s b n)) := by
  intro t c m v mem
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at mem
  split at mem
  · rename_i eq
    cases eq
    exact (Option.some.inj mem).symm
  · exact ok _ _ _ _ mem

-- Fill successors before scoring the current menu. Each recursive call uses one
-- fewer attempt, even when the price is zero and the state stays unchanged.
private def fill (s : S) (b : Nat) : Nat → Table S V → Table S V
  | 0, table =>
    if table.contains (s,b,0) then table else table.insert (s,b,0) (rule.direct s b 0)
  | n+1, table =>
    if table.contains (s,b,n+1) then table
    else if menu.goal s then table.insert (s,b,n+1) (rule.direct s b (n+1))
    else
      let ready := (menu.children s b).foldl (fun acc k => fill k.1 k.2 n acc) table
      ready.insert (s,b,n+1) (rule.step s b n fun t c => rule.lookup ready t c n)

private theorem fill_accurate (s : S) (b n : Nat) (table : Table S V)
    (ok : rule.Accurate table) : rule.Accurate (rule.fill s b n table) := by
  induction n generalizing s b table with
  | zero =>
    rw [fill]
    split
    · exact ok
    · exact ok.add s b 0
  | succ n ih =>
    rw [fill]
    split
    · exact ok
    split
    · exact ok.add s b (n+1)
    · rename_i miss
      have ready : rule.Accurate ((menu.children s b).foldl
          (fun acc k => rule.fill k.1 k.2 n acc) table) :=
        List.foldlRecOn (motive := rule.Accurate) _ _ ok (fun acc valid k _ => ih k.1 k.2 acc valid)
      simp only [rule.lookup_eq ready,← rule.step_eq s b n miss]
      exact ready.add s b (n+1)

/-- Return a lookup function and the number of stored decisions. Queries outside
the prepared branches use the direct rule. -/
def prepare (s : S) (b n : Nat) : (S → Nat → Nat → V) × Nat :=
  let table := rule.fill s b n ∅
  (rule.lookup table, table.size)

theorem prepare_eq (s : S) (b n : Nat) :
    (rule.prepare s b n).1 = rule.direct :=
  rule.lookup_eq (rule.fill_accurate s b n ∅ (by simp [Accurate]))

end Recurrence

private def successRule : Recurrence menu (PolicyValue A) where
  direct := menu.best
  step s b _ next := pick (menu.rate s b fun t c => (next t c).value) (menu.actions s)
  step_eq s b n miss := by rw [best,ite_eq_right miss]

/-- The initial decision and an executable policy sharing the computed decisions.
The count includes terminal and zero-attempt states. -/
structure Solution (S A : Type) where
  first : PolicyValue A
  policy : AttemptPolicy S
  count : Nat

/-- Cache by state, balance and remaining attempts. A query outside the prepared
branches falls back to the direct solver. -/
def solve (s : S) (budget limit : Nat) : Solution S A :=
  let (decideAt,count) := menu.successRule.prepare s budget limit
  ⟨decideAt s budget limit,
    ⟨menu.goal,fun t b n => (decideAt t b n).choice.map (menu.draw t)⟩,count⟩

theorem solve_spec (s : S) (budget limit : Nat) :
    (menu.solve s budget limit).first = menu.best s budget limit ∧
    (menu.solve s budget limit).policy = menu.policy := by
  simp only [solve,Recurrence.prepare_eq]
  exact ⟨rfl,rfl⟩

/-- Use a fresh cache at each budget tested by binary search. -/
def minimumBudgetCached (start : S) (limit cap : Nat) (target : Rat) :=
  Threshold.find? (fun b => decide (target ≤ (menu.solve start b limit).first.value)) cap

theorem minimumBudgetCached_eq (start : S) (limit cap : Nat) (target : Rat) :
    menu.minimumBudgetCached start limit cap target = menu.minimumBudget start limit cap target := by
  simp only [minimumBudgetCached,minimumBudget,fun b => (menu.solve_spec start b limit).1]

/-- The best success probability at zero funds and at each budget where it
strictly increases. The cap is inclusive. -/
def budgetCurve (start : S) (limit cap : Nat) : List (Nat × Rat) :=
  Threshold.changePoints (fun b => (menu.solve start b limit).first.value) cap

theorem budgetCurve_spec (start : S) (limit cap : Nat) :
    (menu.budgetCurve start limit cap).Pairwise (fun x y => x.1 < y.1) ∧
    ∀ b chance, (b,chance) ∈ menu.budgetCurve start limit cap ↔
      b ≤ cap ∧ chance = (menu.best start b limit).value ∧
      (b = 0 ∨ (menu.best start (b-1) limit).value < chance) := by
  simp only [budgetCurve,fun b => (menu.solve_spec start b limit).1]
  have flat : ∀ a b k, a ≤ k → k ≤ b →
      (menu.best start a limit).value = (menu.best start b limit).value →
      (menu.best start k limit).value = (menu.best start a limit).value := by
    intro a b k lo hi eq
    exact Rat.le_antisymm (eq.symm ▸ menu.best_mono start hi limit)
      (menu.best_mono start lo limit)
  obtain ⟨sorted,mem⟩ := Threshold.changePoints_spec
    (fun b => (menu.best start b limit).value) flat cap
  refine ⟨sorted,?_⟩
  intro b chance
  rw [mem]
  have le := menu.best_mono start (Nat.sub_le b 1) limit
  constructor
  · rintro ⟨cap,rfl,zero|diff⟩
    · exact ⟨cap,rfl,Or.inl zero⟩
    · exact ⟨cap,rfl,Or.inr (Rat.lt_of_le_of_ne le diff)⟩
  · rintro ⟨cap,rfl,zero|lt⟩
    · exact ⟨cap,rfl,Or.inl zero⟩
    · exact ⟨cap,rfl,Or.inr fun eq => Rat.not_lt.mpr (eq ▸ Rat.le_refl) lt⟩

/-- Each row gives the least budget that attains its reported probability. -/
theorem budgetCurve_minimum {start : S} {limit cap b : Nat} {chance : Rat}
    (row : (b,chance) ∈ menu.budgetCurve start limit cap) :
    menu.minimumBudgetCached start limit cap chance = some b := by
  obtain ⟨ub,rfl,improved⟩ := ((menu.budgetCurve_spec start limit cap).2 b chance).mp row
  rw [minimumBudgetCached_eq]
  have spec := menu.minimumBudget_spec start limit cap (menu.best start b limit).value
  have hit : (menu.best start b limit).value ≤ menu.policy.successChance start b limit := by
    rw [policy_successChance]
    exact Rat.le_refl
  split at spec <;> rename_i h <;> rw [h]
  · exact False.elim (spec b ub menu.policy menu.allows_policy hit)
  · rename_i k
    have le := spec.2.2 b menu.policy menu.allows_policy hit
    apply congrArg some
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro lt
    have lower := spec.2.1
    rw [policy_successChance] at lower
    exact Rat.not_lt.mpr (Rat.le_trans lower
      (menu.best_mono start (show k ≤ b-1 by omega) limit)) (improved.resolve_left (by omega))

/-- Find the least attempt limit that reaches the target at this budget.
Probe short horizons before evaluating the inclusive cap. -/
def minimumAttempts (start : S) (budget cap : Nat) (target : Rat) :=
  Threshold.findGrowing? (fun n => decide (target ≤ (menu.solve start budget n).first.value)) cap

theorem minimumAttempts_spec (start : S) (budget cap : Nat) (target : Rat) :
    match menu.minimumAttempts start budget cap target with
    | none => ∀ n, n ≤ cap → ∀ p, menu.Allows p → ¬target ≤ p.successChance start budget n
    | some n => n ≤ cap ∧ target ≤ menu.policy.successChance start budget n ∧
        ∀ k p, menu.Allows p → target ≤ p.successChance start budget k → n ≤ k := by
  have spec := Threshold.findGrowing_spec
    (fun n => decide (target ≤ (menu.solve start budget n).first.value))
    (fun n => target ≤ (menu.best start budget n).value)
    (fun n => by simp [(menu.solve_spec start budget n).1])
    (fun hit le => Rat.le_trans hit (menu.best_mono_resources start (Nat.le_refl _) le)) cap
  unfold minimumAttempts
  split at spec <;> rename_i h <;> rw [h]
  · exact fun k le p legal ok => spec k le (Rat.le_trans ok (menu.best_optimal legal start budget k))
  · simp only [policy_successChance]
    exact ⟨spec.2.1,spec.1,fun k p legal ok =>
      spec.2.2 k (Rat.le_trans ok (menu.best_optimal legal start budget k))⟩

-- If success requires a draw, every feasible budget must pay for an opening.
-- Use cap + 1 when the menu has no affordable action.
private def openingFloor (start : S) (cap : Nat) (target : Rat) :=
  if menu.goal start ∨ target ≤ 0 then 0
  else (menu.actions start).foldr (fun a b => min (menu.draw start a).cost b) (cap+1)

omit [Hashable S] in
private theorem openingFloor_le (start : S) (cap n b : Nat) (target : Rat)
    (hit : target ≤ (menu.best start b n).value) : menu.openingFloor start cap target ≤ b := by
  unfold openingFloor
  split
  · exact Nat.zero_le _
  rename_i active
  have miss : ¬menu.goal start := fun h => active (Or.inl h)
  cases choice : (menu.best start b n).choice with
  | none =>
    rw [← policy_successChance] at hit
    have zero : menu.policy.successChance start b n = 0 := by
      cases n with
      | zero => simp [AttemptPolicy.successChance_zero,policy,miss]
      | succ n => simp [AttemptPolicy.successChance_step,policy,miss,choice]
    exact False.elim (active (Or.inr (zero ▸ hit)))
  | some a =>
    obtain ⟨mem,price⟩ := menu.best_choice choice
    apply Nat.le_trans _ price
    generalize menu.actions start = xs at mem ⊢
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp mem with rfl|m
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih m)

/-- Minimal (attempt limit, budget) pairs that reach the target. Both caps are
inclusive. Results appear in increasing order of attempts. -/
def resourceFrontier (start : S) (maxAttempts maxBudget : Nat) (target : Rat) :=
  Threshold.minimalPairsFrom (fun n b => decide (target ≤ (menu.solve start b n).first.value))
    (menu.openingFloor start maxBudget target) maxAttempts maxBudget

theorem resourceFrontier_spec (start : S) (maxAttempts maxBudget : Nat) (target : Rat) :
    (menu.resourceFrontier start maxAttempts maxBudget target).Pairwise
      (fun p q => p.1 < q.1) ∧
    ∀ n b, (n,b) ∈ menu.resourceFrontier start maxAttempts maxBudget target ↔
      n ≤ maxAttempts ∧ b ≤ maxBudget ∧ target ≤ menu.policy.successChance start b n ∧
      ∀ k c, k ≤ n → c ≤ b → ∀ p, menu.Allows p → target ≤ p.successChance start c k →
        k = n ∧ c = b := by
  simp only [resourceFrontier,fun b n => (menu.solve_spec start b n).1,policy_successChance]
  obtain ⟨sorted,mem⟩ := Threshold.minimalPairsFrom_spec
    (fun n b => decide (target ≤ (menu.best start b n).value)) (by
      intro n b k c time funds ok
      exact decide_eq_true (Rat.le_trans (of_decide_eq_true ok)
        (menu.best_mono_resources start funds time)))
    (menu.openingFloor start maxBudget target) maxAttempts maxBudget
  refine ⟨sorted,?_⟩
  intro n b
  rw [mem]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hn,_,hb,hit,minimal⟩
    refine ⟨hn,hb,hit,?_⟩
    intro k c time funds p legal ok
    have pass := Rat.le_trans ok (menu.best_optimal legal start c k)
    exact minimal k c time (menu.openingFloor_le start maxBudget k c target pass) funds pass
  · rintro ⟨hn,hb,hit,minimal⟩
    refine ⟨hn,menu.openingFloor_le start maxBudget n b target hit,hb,hit,fun k c time _ funds ok =>
      minimal k c time funds menu.policy menu.allows_policy ?_⟩
    rwa [policy_successChance]

/-- Every feasible allocation within the caps has a listed alternative that
requires no more attempts and no more money. -/
theorem resourceFrontier_covers {start : S} {maxAttempts maxBudget : Nat} {target : Rat}
    (n b : Nat) (hn : n ≤ maxAttempts) (hb : b ≤ maxBudget)
    (p : AttemptPolicy S) (legal : menu.Allows p) (hit : target ≤ p.successChance start b n) :
    ∃ row ∈ menu.resourceFrontier start maxAttempts maxBudget target,
      row.1 ≤ n ∧ row.2 ≤ b := by
  by_cases smaller : ∃ k c, k ≤ n ∧ c ≤ b ∧ k+c < n+b ∧
      target ≤ menu.policy.successChance start c k
  · obtain ⟨k,c,kn,cb,lt,ok⟩ := smaller
    obtain ⟨row,mem,hk,hc⟩ := resourceFrontier_covers k c
      (Nat.le_trans kn hn) (Nat.le_trans cb hb) menu.policy menu.allows_policy ok
    exact ⟨row,mem,Nat.le_trans hk kn,Nat.le_trans hc cb⟩
  refine ⟨(n,b),((menu.resourceFrontier_spec start maxAttempts maxBudget target).2 n b).mpr
    ⟨hn,hb,?_,?_⟩,Nat.le_refl _,Nat.le_refl _⟩
  · rw [policy_successChance]
    exact Rat.le_trans hit (menu.best_optimal legal start b n)
  intro k c kn cb q allowed ok
  have no : ¬k+c < n+b := by
    intro lt
    refine smaller ⟨k,c,kn,cb,lt,?_⟩
    rw [policy_successChance]
    exact Rat.le_trans ok (menu.best_optimal allowed start c k)
  omega
termination_by n+b
decreasing_by omega

/-- An available choice reports its price, success probability with optimal
continuation and probability lost relative to the best first choice. -/
inductive ActionValue (A : Type) where
  | unavailable (action : A) (cost : Nat)
  | available (action : A) (cost : Nat) (chance loss : Rat)
  deriving DecidableEq, Repr

private def compareAt (decideAt : S → Nat → Nat → PolicyValue A)
    (s : S) (budget n : Nat) : List (ActionValue A) :=
  let top := (decideAt s budget (n+1)).value
  (menu.actions s).map fun a =>
    let step := menu.draw s a
    if step.cost ≤ budget then
      let chance := step.table.expectation fun t => (decideAt t (budget-step.cost) n).value
      .available a step.cost chance (top-chance)
    else .unavailable a step.cost

/-- Compare the listed first draws in order, sharing one cache for all continuations.
There is no decision to make at the goal or with zero attempts left. -/
def actionValues (s : S) (budget : Nat) : Nat → List (ActionValue A)
  | 0 => []
  | n+1 =>
    if menu.goal s then []
    else menu.compareAt (menu.successRule.prepare s budget (n+1)).1 s budget n

theorem actionValues_eq (s : S) (budget n : Nat) :
    menu.actionValues s budget (n+1) =
      if menu.goal s then [] else (menu.actions s).map fun a =>
        let step := menu.draw s a
        if step.cost ≤ budget then
          let chance := step.table.expectation fun t => (menu.best t (budget-step.cost) n).value
          ActionValue.available a step.cost chance ((menu.best s budget (n+1)).value-chance)
        else .unavailable a step.cost := by
  simp only [actionValues,Recurrence.prepare_eq,compareAt]
  rfl

private def overrideAt (p : AttemptPolicy S) (s : S) (budget limit : Nat) (a : A) :
    AttemptPolicy S where
  goal := menu.goal
  choose t b n :=
    if t = s ∧ b = budget ∧ n = limit then some (menu.draw s a) else p.choose t b n

/-- Try an available first draw, then follow the optimal policy. Pass the same
starting state, budget and limit to outcomes. -/
def startWith? [DecidableEq A] (s : S) (budget limit : Nat) (a : A) : Option (AttemptPolicy S) :=
  if 0 < limit ∧ ¬menu.goal s ∧ a ∈ menu.actions s ∧ (menu.draw s a).cost ≤ budget then
    some (menu.overrideAt (menu.solve s budget limit).policy s budget limit a)
  else none

theorem startWith?_spec [DecidableEq A] {s : S} {budget limit : Nat} {a : A}
    {p : AttemptPolicy S} (ok : menu.startWith? s budget limit a = some p) :
    menu.Allows p ∧ p.choose s budget limit = some (menu.draw s a) := by
  simp only [startWith?,(menu.solve_spec s budget limit).2] at ok
  split at ok
  · rename_i valid
    cases ok
    refine ⟨⟨rfl,?_⟩,by simp [overrideAt]⟩
    intro t b n step hit
    simp only [overrideAt] at hit
    split at hit
    · rename_i eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨a,valid.2.2.1,Option.some.inj hit⟩
    · exact menu.allows_policy.2 t b n step hit
  · contradiction

omit [Hashable S] in
private theorem after_first (s : S) (budget limit : Nat) (a : A) (t : S) (b n : Nat)
    (lt : n < limit) :
    (menu.overrideAt menu.policy s budget limit a).successChance t b n =
      (menu.best t b n).value := by
  rw [← menu.policy_successChance]
  induction n generalizing t b with
  | zero => rw [AttemptPolicy.successChance_zero,AttemptPolicy.successChance_zero]; rfl
  | succ n ih =>
    rw [AttemptPolicy.successChance_step,AttemptPolicy.successChance_step]
    simp only [ih (lt := by omega)]
    simp [overrideAt,Nat.ne_of_lt lt,policy]
    rfl

/-- The reported chance is attainable and bounds every allowed policy that
starts with this draw. The loss measures only the effect of the first decision. -/
theorem available_spec [DecidableEq A] {s : S} {budget n cost : Nat} {a : A}
    {chance loss : Rat} (mem : .available a cost chance loss ∈ menu.actionValues s budget (n+1)) :
    a ∈ menu.actions s ∧ cost = (menu.draw s a).cost ∧ cost ≤ budget ∧
    loss = (menu.best s budget (n+1)).value - chance ∧ 0 ≤ loss ∧
    (∃ p, menu.startWith? s budget (n+1) a = some p ∧
      p.successChance s budget (n+1) = chance) ∧
    ∀ p, menu.Allows p → p.choose s budget (n+1) = some (menu.draw s a) →
      p.successChance s budget (n+1) ≤ chance := by
  rw [actionValues_eq] at mem
  split at mem
  · contradiction
  rename_i active
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  dsimp only at eq
  split at eq
  · rename_i enough
    cases eq
    let v := (menu.draw s a).table.expectation fun t =>
      (menu.best t (budget-(menu.draw s a).cost) n).value
    let p := menu.overrideAt menu.policy s budget (n+1) a
    have ok : menu.startWith? s budget (n+1) a = some p := by
      simp [startWith?,active,hx,enough,(menu.solve_spec s budget (n+1)).2,p]
    have reaches : p.successChance s budget (n+1) = v := by
      unfold p
      rw [AttemptPolicy.successChance_step]
      simp only [menu.after_first s budget (n+1) a _ _ n (Nat.lt_succ_self n)]
      simp [overrideAt,active,enough,v]
    refine ⟨hx,rfl,enough,rfl,?_,⟨p,ok,reaches⟩,?_⟩
    · apply (Rat.le_iff_sub_nonneg _ _).mp
      change v ≤ _
      rw [← reaches]
      exact menu.best_optimal (menu.startWith?_spec ok).1 _ _ _
    · intro p allowed chosen
      rw [AttemptPolicy.successChance_step,allowed.1,chosen]
      simp only [active, Bool.false_eq_true,↓reduceIte,ite_eq_left enough]
      apply Distribution.expectation_mono
      exact fun t _ => menu.best_optimal allowed t _ _
  · contradiction

end Cache
end AttemptMenu
end Gamelib
