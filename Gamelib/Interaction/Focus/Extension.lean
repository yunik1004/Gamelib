import Gamelib.Interaction.Focus.Basic

/-! Extend a single screen with movement bindings that leave existing controls intact. -/

namespace Gamelib.Panel

variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (screen : S) (keys : List K)

/-- A new move needs two live widgets and a device key with no movement
or activation binding at its source. A blocked move still owns its key. -/
def canAddMove (e : Edge I K) : Bool :=
  let live := p.focusScope plan screen
  live.contains e.source && live.contains e.target && keys.contains e.action &&
    ((plan.moves screen).step e.source e.action).isNone &&
    (plan.activate screen e.source e.action).isNone

variable [DecidableEq S] (rows : Transitions I K)

/-- Append eligible rows on this screen only. If proposals compete for the
same free key, the first eligible row wins. -/
def addFocusMoves : FocusPlan I S K A :=
  let moves := plan.moves screen ++ rows.filter (p.canAddMove plan screen keys)
  {plan with moves := fun s => if s = screen then moves else plan.moves s}

theorem addFocusMoves_nil :
    p.addFocusMoves plan screen keys [] = plan := by
  have same : (fun s => if s = screen then plan.moves screen else plan.moves s) = plan.moves := by
    funext s
    split
    · subst s
      rfl
    · rfl
  simp only [addFocusMoves,List.filter_nil,List.append_nil,same]

/-- Only an unbound key can change its outcome. This includes preserving
rejected activations, blocked moves and lost-focus errors. -/
theorem addFocusMoves_step (game : System S A E) (current : S × I) (key : K)
    (bound : p.focusStep game plan current key ≠ .error .unbound) :
    p.focusStep game (p.addFocusMoves plan screen keys rows) current key =
      p.focusStep game plan current key := by
  obtain ⟨s,i⟩ := current
  unfold focusStep at bound ⊢
  simp only [addFocusMoves,focusScope] at bound ⊢
  by_cases same : s = screen
  · subst s
    simp only [↓reduceIte,Transitions.step_append]
    cases h : (plan.moves screen).step i key with
    | some dest => rfl
    | none =>
      by_cases free : plan.activate screen i key = none
      · simp [h,free] at bound
        by_cases mem : i ∈ p.focusOrder screen
        · simp [bound mem]
        · simp [mem]
      · have no : Transitions.step (rows.filter (p.canAddMove plan screen keys)) i key =
            none := by
          apply (Transitions.step_eq_none_iff ..).mpr
          intro e mem src act
          have ok := (List.mem_filter.mp mem).2
          simp [canAddMove,src,act,free] at ok
        rw [no]
        rfl
  · simp [same]

theorem addFocusMoves_replay (game : System S A E) {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui) :
    ∃ updated, p.controller game (p.addFocusMoves plan screen keys rows) start = .ok updated ∧
      ∀ path out, ui.replay path = some out → updated.replay path = some out := by
  refine p.controller_replay_of_step game plan (p.addFocusMoves plan screen keys rows) rfl ?_ built
  intro current key out hit
  rw [p.addFocusMoves_step plan screen keys rows game current key (by simp [hit]),hit]

end Gamelib.Panel
