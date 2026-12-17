import Gamelib.Interaction.Focus.Basic

/-! Restore focus by position when the preferred destination disappears. -/

namespace Gamelib

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Prefer the plan's restore target. When it disappears, keep the old
position among live widgets, clamped to the last remaining position.
An empty scope leaves the original lost-focus diagnostic intact. -/
def keepFocusIndex : FocusPlan I S K A :=
  {plan with restore := fun before i a after =>
    let target := plan.restore before i a after
    let live := p.focusScope plan after
    if live.contains target then target
    else if h : 0 < live.length then
      live[min ((p.focusScope plan before).idxOf i) (live.length-1)]'(
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega))
    else target}

omit [DecidableEq K] in
theorem keepFocusIndex_preferred (before : S) (i : I) (a : A) (after : S)
    (available : plan.restore before i a after ∈ p.focusScope plan after) :
    (p.keepFocusIndex plan).restore before i a after = plan.restore before i a after := by
  simp [keepFocusIndex,available]

omit [DecidableEq K] in
theorem keepFocusIndex_position (before : S) (i : I) (a : A) (after : S)
    (missing : plan.restore before i a after ∉ p.focusScope plan after)
    (nonempty : 0 < (p.focusScope plan after).length) :
    let live := p.focusScope plan after
    let pos := (p.focusScope plan before).idxOf i
    live[min pos (live.length-1)]? = some ((p.keepFocusIndex plan).restore before i a after) := by
  have lt : min ((p.focusScope plan before).idxOf i) ((p.focusScope plan after).length-1) <
      (p.focusScope plan after).length := by omega
  simp [keepFocusIndex,missing,nonempty,List.getElem?_eq_getElem lt]

omit [DecidableEq K] in
theorem keepFocusIndex_live (before : S) (i : I) (a : A) (after : S) :
    (p.keepFocusIndex plan).restore before i a after ∈ p.focusScope plan after ↔
      p.focusScope plan after ≠ [] := by
  constructor
  · intro mem empty
    rw [empty] at mem
    contradiction
  · intro nonempty
    by_cases available : plan.restore before i a after ∈ p.focusScope plan after
    · rwa [keepFocusIndex_preferred _ _ _ _ _ _ available]
    exact List.mem_of_getElem? (p.keepFocusIndex_position plan before i a after available
      (List.length_pos_iff.mpr nonempty))

/-- Once the game accepts an activation, only an empty destination scope can
prevent restoration under this policy. -/
theorem keepFocusIndex_activation {s : S} {i : I} {key : K} {a : A} {out : Change S E}
    (live : i ∈ p.focusScope plan s) (noMove : (plan.moves s).step i key = none)
    (activate : plan.activate s i key = some a) (accepted : game.step s a = some out) :
    p.focusStep game (p.keepFocusIndex plan) (s,i) key =
      if p.focusScope plan out.state = [] then .error (.lostFocus (plan.restore s i a out.state))
      else .ok ⟨(out.state,(p.keepFocusIndex plan).restore s i a out.state),out.signals⟩ := by
  have scope (ctx : S) : p.focusScope (p.keepFocusIndex plan) ctx = p.focusScope plan ctx := rfl
  have moves : (p.keepFocusIndex plan).moves = plan.moves := rfl
  have act : (p.keepFocusIndex plan).activate = plan.activate := rfl
  by_cases empty : p.focusScope plan out.state = []
  · have stale : (p.keepFocusIndex plan).restore s i a out.state = plan.restore s i a out.state := by
      simp [keepFocusIndex,empty]
    simp [focusStep,scope,moves,act,live,noMove,activate,accepted,empty,stale]
  · have target := (p.keepFocusIndex_live plan s i a out.state).mpr empty
    simp [focusStep,scope,moves,act,live,noMove,activate,accepted,empty,target]

theorem keepFocusIndex_step {current : S × I} {key : K} {out : Change (S × I) E}
    (hit : p.focusStep game plan current key = .ok out) :
    p.focusStep game (p.keepFocusIndex plan) current key = .ok out := by
  unfold focusStep at hit ⊢
  dsimp only at hit ⊢
  have scope (ctx : S) : p.focusScope (p.keepFocusIndex plan) ctx = p.focusScope plan ctx := rfl
  have moves : (p.keepFocusIndex plan).moves = plan.moves := rfl
  have act : (p.keepFocusIndex plan).activate = plan.activate := rfl
  simp only [scope,moves,act]
  split at hit
  · contradiction
  rename_i h
  simp only [h,Bool.false_eq_true,↓reduceIte]
  split at hit
  · exact hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  split at hit
  · rename_i available
    simpa only [p.keepFocusIndex_preferred plan _ _ _ _ (List.contains_iff_mem.mp available),
      available,↓reduceIte] using hit
  · contradiction

/-- Switching to index fallback preserves every successful recording. -/
theorem keepFocusIndex_replay {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui) :
    ∃ updated, p.controller game (p.keepFocusIndex plan) start = .ok updated ∧
      ∀ keys out, ui.replay keys = some out → updated.replay keys = some out := by
  exact p.controller_replay_of_step game plan (p.keepFocusIndex plan) rfl
    (fun _ _ _ hit => p.keepFocusIndex_step game plan hit) built

end Panel
end Gamelib
