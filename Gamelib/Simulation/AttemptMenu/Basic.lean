import Gamelib.Simulation.AttemptPlan
import Gamelib.Simulation.Policy.Value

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

-- A strict improvement keeps the first positive tie and needs no reversed list.
private def improve (score : A → Rat) (best : PolicyValue A) (a : A) : PolicyValue A :=
  let v := score a
  if best.value < v then ⟨some a,v⟩ else best

private def pickForward (score : A → Rat) (options : List A) : PolicyValue A :=
  options.foldl (improve score) ⟨none,0⟩

@[csimp] private theorem pick_eq : @pick = @pickForward := by
  funext A score options
  have scan (xs : List A) (best : PolicyValue A) (nonneg : 0 ≤ best.value) :
      xs.foldl (improve score) best =
        if best.value < (pick score xs).value then pick score xs else best := by
    induction xs generalizing best with
    | nil => simp [pick, Rat.not_lt.mpr nonneg]
    | cons a xs ih =>
      rw [List.foldl_cons, ih, pick]
      all_goals simp only [improve] <;> grind
  unfold pickForward
  rw [scan options ⟨none,0⟩ Rat.le_refl]
  have spec := (pick_spec score options).2.2
  cases h : pick score options with
  | mk choice value =>
    rw [h] at spec
    cases choice <;> simp_all

private theorem pick_choice_eq_find (score : A → Rat) (xs : List A) :
    (pick score xs).choice = xs.find? fun a =>
      decide (0 < score a ∧ score a = (pick score xs).value) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [pick]
    split
    · rename_i win
      simp [win.1]
    · rename_i lose
      have skip : ¬ (0 < score a ∧ score a = (pick score xs).value) := by
        rintro ⟨pos,eq⟩
        exact lose ⟨pos,by rw [eq]; exact Rat.le_refl⟩
      rw [List.find?_cons,decide_eq_false skip]
      exact ih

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


/-- Score one nonterminal decision using caller-supplied continuation values. -/
def bestStep (s : S) (budget : Nat) (future : S → Nat → Rat) : PolicyValue A :=
  pick (menu.rate s budget future) (menu.actions s)

omit [DecidableEq S] in
theorem best_step (s : S) (budget n : Nat) (miss : ¬menu.goal s) :
    menu.best s budget (n+1) = menu.bestStep s budget fun t b => (menu.best t b n).value := by
  rw [best,ite_eq_right miss]
  rfl

omit [DecidableEq S] in
/-- At a nonterminal decision, choose the first action reaching the optimal
positive success probability. If no action does, stop. -/
theorem best_choice_eq_find (s : S) (budget n : Nat) (miss : ¬menu.goal s) :
    (menu.best s budget (n+1)).choice = (menu.actions s).find? fun a =>
      let step := menu.draw s a
      let chance := if step.cost ≤ budget then
        step.table.expectation (fun t => (menu.best t (budget-step.cost) n).value)
        else 0
      decide (0 < chance ∧ chance = (menu.best s budget (n+1)).value) := by
  rw [menu.best_step s budget n miss]
  exact pick_choice_eq_find _ _

omit [DecidableEq S] in
theorem best_bounds (s : S) (budget n : Nat) :
    0 ≤ (menu.best s budget n).value ∧ (menu.best s budget n).value ≤ 1 := by
  induction n generalizing s budget with
  | zero => rw [best]; split <;> dsimp only <;> decide
  | succ n ih =>
    rw [best]
    split
    · dsimp only; decide
    let score := menu.rate s budget fun t b => (menu.best t b n).value
    have spec := pick_spec score (menu.actions s)
    refine ⟨spec.1,?_⟩
    have choice := spec.2.2
    cases h : (pick score (menu.actions s)).choice <;> rw [h] at choice
    · rw [choice]; decide
    · rename_i a
      rw [choice.2.2]
      unfold score rate
      dsimp only
      split
      · let d := (menu.draw s a).table
        have one : d.expectation (fun _ => 1) = 1 := by
          simpa [Distribution.expectation_zero,Rat.add_zero] using d.expectation_add_const 1 (fun _ => 0)
        rw [← one]
        apply Distribution.expectation_mono
        exact fun t _ => (ih t _).2
      · decide

/-- Check a probability target. A nonpositive target always passes and a target
above one always fails, even when the attempt limit is large. -/
def reaches (s : S) (budget limit : Nat) (target : Rat) : Bool :=
  if target ≤ 0 then true else if 1 < target then false
  else decide (target ≤ (menu.best s budget limit).value)

omit [DecidableEq S] in
theorem reaches_eq (s : S) (budget limit : Nat) (target : Rat) :
    menu.reaches s budget limit target = decide (target ≤ (menu.best s budget limit).value) := by
  obtain ⟨lo,hi⟩ := menu.best_bounds s budget limit
  unfold reaches
  split
  · exact (decide_eq_true (Rat.le_trans ‹_› lo)).symm
  split
  · exact (decide_eq_false (fun h => Rat.not_lt.mpr (Rat.le_trans h hi) ‹_›)).symm
  · rfl

end AttemptMenu
end Gamelib
