import Gamelib.Simulation.AttemptMenu.Cache

namespace Gamelib.AttemptMenu
variable {S A : Type} (menu : AttemptMenu S A)
variable [DecidableEq S] [Hashable S]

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

end Gamelib.AttemptMenu
