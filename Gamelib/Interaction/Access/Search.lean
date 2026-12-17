import Gamelib.Interaction.Access.Action
import Gamelib.Interaction.Binding
import Gamelib.Verification.Reachability.Search

namespace Gamelib

namespace Panel
variable {I K A S E : Type} [DecidableEq I] [DecidableEq A]
  (p : Panel I S K A) (game : System S A E)
variable (probes : S → List (ActionProbe I K A S E))
variable [DecidableEq S] [Hashable S] [DecidableEq K]

/-- Find a shortest pointer replay to a state with a failing requirement.
The returned path stops before the probe itself. -/
def findActionIssue (inputs : List (Input Unit K Point2)) (limit : Nat) :=
  (p.binding.controller game id).findRoute inputs limit
    (fun state => (p.firstActionIssue game state probes).isSome)

theorem findActionIssue_sound (inputs : List (Input Unit K Point2)) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ i ∈ path, i ∈ inputs) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ p.ActionWorks game out.state test)
      limit (p.findActionIssue game probes inputs limit) := by
  apply RouteResult.Spec.transfer ((p.binding.controller game id).findRoute_sound rfl)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstActionIssue_none_iff]

end Panel
end Gamelib
