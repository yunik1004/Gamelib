import Gamelib.Verification.Focus.Basic
import Gamelib.Verification.Reachability.Search

/-! Find shortest paths to focus failures and routes to and from live widgets. -/

namespace Gamelib

/-- Navigation to a widget and from that widget to any designated exit. -/
structure FocusPaths (I K : Type) where
  widget : I
  enter : RouteResult K
  leave : RouteResult K
  deriving Repr, DecidableEq

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (s : S)

variable [Hashable I]

section
variable [DecidableEq S] [Hashable S] (ui : System (S × I) K E)
  (keys : List K) (pairs : List (K × K))

/-- Find a shortest controller prefix reaching a failed return check.
Only the prefix uses the search budget. The two probe keys are separate. -/
def findFocusReturnIssue (limit : Nat) : RouteResult K :=
  if pairs.isEmpty then .unreachable
  else ui.findRoute keys limit fun st => (p.focusReturnIssue plan st.1 st.2 pairs).isSome

theorem findFocusReturnIssue_spec (limit : Nat) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧ ∃ out,
      ui.replay path = some out ∧ ¬p.ReversibleFocus plan out.state.1 out.state.2 pairs)
      limit (p.findFocusReturnIssue plan ui keys pairs limit) := by
  unfold findFocusReturnIssue
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty,RouteResult.Spec,ReversibleFocus]
  apply RouteResult.Spec.transfer (ui.findRoute_sound (actions := keys) (limit := limit)
    (goal := fun st => (p.focusReturnIssue plan st.1 st.2 pairs).isSome) rfl)
  intro path
  simp [System.Reaches,← focusReturnIssue_eq_none,Option.isSome_iff_ne_none]

end

/-- Check every live in-scope widget with the supplied device keys. The scope
size bounds the number of moves in any shortest simple path. -/
def focusPaths (start : I) (keys : List K) (exits : List I) :
    Except (FocusIssue I) (List (FocusPaths I K)) :=
  let live := p.focusScope plan s
  if !p.valid then .error .invalidPanel
  else if !live.contains start then .error (.unavailable start)
  else .ok (live.map fun i =>
    ⟨i,(p.movement plan s start).findRoute keys live.length (· == i),
      (p.movement plan s i).findRoute keys live.length exits.contains⟩)

theorem focusPaths_spec {start : I} {keys : List K} {exits : List I}
    {rows : List (FocusPaths I K)}
    (checked : p.focusPaths plan s start keys exits = .ok rows) :
    rows.map FocusPaths.widget = p.focusScope plan s ∧
    ∀ row ∈ rows,
      (p.movement plan s start).RouteSpec keys (p.focusScope plan s).length
        (· == row.widget) row.enter ∧
      (p.movement plan s row.widget).RouteSpec keys (p.focusScope plan s).length
        exits.contains row.leave := by
  unfold focusPaths at checked
  dsimp only at checked
  split at checked
  · contradiction
  split at checked
  · contradiction
  cases checked
  constructor
  · simp [Function.comp_def]
  intro row mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨System.findRoute_sound _ rfl,System.findRoute_sound _ rfl⟩

end Panel
end Gamelib
