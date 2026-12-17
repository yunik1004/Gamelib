import Gamelib.Interaction.Pointer.Outcome
import Gamelib.Interaction.Binding
import Gamelib.Verification.Reachability.Issues
import Gamelib.Interaction.Pointer.Cover

/-! Compare exact click responses and search for a shortest setup to a mismatch. -/

namespace Gamelib.Panel
section ClickChecks
variable {I S K A E R : Type} (p : Panel I S K A) (game : System S A E)

variable (observe : Change S E → R)

variable [DecidableEq I] [DecidableEq A] [DecidableEq R]
  (expected : S → List (Input Unit K Point2 × ClickOutcome I A R))

variable [DecidableEq S] [Hashable S] [DecidableEq K] (inputs : List (Input Unit K Point2))

/-- Find a shortest accepted setup reaching a screen with a wrong click response.
The opening screen has depth zero. Probe coordinates need not occur in the setup inputs. -/
def diagnoseClickMismatch (limit : Nat) :=
  (p.binding.controller game id).findStateIssue
    (p.firstClickMismatch game observe expected) inputs limit

theorem diagnoseClickMismatch_found {limit : Nat} {path : List (Input Unit K Point2)}
    {s : S} {issue : ClickMismatch I K A R}
    (found : p.diagnoseClickMismatch game observe expected inputs limit = .found path s issue) :
    (p.binding.controller game id).endpoint game.initial path = some s ∧
      p.firstClickMismatch game observe expected s = some issue :=
  (p.binding.controller game id).findStateIssue_found _ inputs limit found

variable {p inputs} {controls : List K}

/-- A cover preserves shortest setups and exclusions over all viewport coordinates.
Only the destination checks listed in the requirements contribute failures. -/
theorem PointerCover.diagnoseClickMismatch_sound (cover : p.PointerCover controls inputs)
    (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ i want, (i,want) ∈ expected out.state ∧ p.clickOutcome game observe out.state i ≠ want)
      limit (p.diagnoseClickMismatch game observe expected inputs limit).route := by
  rw [diagnoseClickMismatch,System.findStateIssue_route]
  apply RouteResult.Spec.transfer (cover.route_sound game limit
    (fun s => (p.firstClickMismatch game observe expected s).isSome))
  intro path
  simp [Option.isSome_iff_ne_none,firstClickMismatch_eq_none]

/-- Every listed check passes after any allowed setup within the certified bound,
including setups that use coordinates omitted by the representative cover. -/
theorem PointerCover.diagnoseClickMismatch_clear (cover : p.PointerCover controls inputs)
    {limit : Nat} {path : List (Input Unit K Point2)}
    (bound : (p.diagnoseClickMismatch game observe expected inputs limit).route.ExcludesThrough
      limit path.length)
    (allowed : ∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value)
    {out : Change S E} (run : (p.binding.controller game id).replay path = some out)
    {i : Input Unit K Point2} {want : ClickOutcome I A R} (listed : (i,want) ∈ expected out.state) :
    p.clickOutcome game observe out.state i = want := by
  apply Classical.byContradiction
  intro bad
  exact (cover.diagnoseClickMismatch_sound game observe expected limit).excludes bound
    (Nat.le_refl _) ⟨allowed,out,run,i,want,listed,bad⟩

end ClickChecks

end Gamelib.Panel
