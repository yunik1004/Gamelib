import Gamelib.Verification.Reachability.Issues
import Gamelib.Verification.Reachability.Permitted
import Gamelib.Verification.Save.Basic
import Gamelib.Verification.Reachability.Search

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

variable [DecidableEq S]
variable [Hashable S] [DecidableEq A]

/-- Search only the inputs offered at each state. The limit counts inputs up
to the checkpoint, including paths through states where saving is disabled. -/
def findLossBy (choices : S → List A) (limit : Nat) :=
  game.findRouteBy choices limit fun s => canSave s && (codec.diagnose s).isSome

theorem findLossBy_sound {choices : S → List A} {limit : Nat} {result : RouteResult A}
    (hit : codec.findLossBy game canSave choices limit = result) :
    RouteResult.Spec (fun path => game.Permitted choices game.initial path ∧
      ∃ out, game.replay path = some out ∧ canSave out.state ∧
        codec.decode (codec.encode out.state) ≠ some out.state) limit result := by
  apply RouteResult.Spec.transfer (game.findRouteBy_sound
    (goal := fun s => canSave s && (codec.diagnose s).isSome) hit)
  intro path
  simp [System.ReachesBy,Option.isSome_iff_ne_none,codec.diagnose_iff]

theorem lossless_of_unreachableBy {choices : S → List A} {limit : Nat}
    (hit : codec.findLossBy game canSave choices limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ choices s) :
    codec.Lossless game canSave := by
  intro s reach save
  have clear := game.findRouteBy_unreachable
    (goal := fun s => canSave s && (codec.diagnose s).isSome) hit covers reach
  simpa [save,codec.diagnose_iff] using clear

/-- Find the shortest route to a permitted save that fails to restore exactly. -/
def findLoss (actions : List A) (limit : Nat) :=
  game.findRoute actions limit fun s => canSave s && (codec.diagnose s).isSome

theorem findLoss_sound {actions : List A} {limit : Nat} {result : RouteResult A}
    (hit : codec.findLoss game canSave actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, game.replay path = some out ∧ canSave out.state ∧
        codec.decode (codec.encode out.state) ≠ some out.state) limit result := by
  have cert := game.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => canSave s && (codec.diagnose s).isSome) hit
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,codec.diagnose_iff]

theorem lossless_of_unreachable {actions : List A} {limit : Nat}
    (hit : codec.findLoss game canSave actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    codec.Lossless game canSave := by
  exact codec.lossless_of_unreachableBy game canSave (choices := fun _ => actions) hit covers

private def checkpointIssue (s : S) :=
  if canSave s then codec.diagnose s else none

/-- Report the shortest path, checkpoint, stored data and restoration failure.
The input menu is evaluated at the source of each step. -/
def diagnoseLossBy (choices : S → List A) (limit : Nat) :=
  game.findStateIssueBy (codec.checkpointIssue canSave) choices limit

/-- Use a fixed input list at every state. -/
def diagnoseLoss (actions : List A) (limit : Nat) :=
  codec.diagnoseLossBy game canSave (fun _ => actions) limit

theorem diagnoseLossBy_route (choices : S → List A) (limit : Nat) :
    (codec.diagnoseLossBy game canSave choices limit).route =
      codec.findLossBy game canSave choices limit := by
  rw [diagnoseLossBy,System.findStateIssueBy_route,findLossBy]
  congr 1
  funext s
  cases h : canSave s <;> simp [checkpointIssue,h]

theorem diagnoseLoss_route (actions : List A) (limit : Nat) :
    (codec.diagnoseLoss game canSave actions limit).route =
      codec.findLoss game canSave actions limit :=
  codec.diagnoseLossBy_route game canSave (fun _ => actions) limit

theorem diagnoseLossBy_found {choices : S → List A} {limit : Nat} {path : List A}
    {s : S} {why : Issue S D}
    (hit : codec.diagnoseLossBy game canSave choices limit = .found path s why) :
    game.Permitted choices game.initial path ∧ game.endpoint game.initial path = some s ∧
      canSave s ∧ codec.diagnose s = some why := by
  obtain ⟨run,issue⟩ := game.findStateIssueBy_found (codec.checkpointIssue canSave) choices limit hit
  have route := codec.diagnoseLossBy_route game canSave choices limit
  rw [hit,RouteReport.route] at route
  have cert := codec.findLossBy_sound game canSave route.symm
  exact ⟨cert.1.1,run,by simpa [checkpointIssue] using issue⟩

theorem diagnoseLoss_found {actions : List A} {limit : Nat} {path : List A}
    {s : S} {why : Issue S D}
    (hit : codec.diagnoseLoss game canSave actions limit = .found path s why) :
    (∀ a ∈ path, a ∈ actions) ∧ game.endpoint game.initial path = some s ∧
      canSave s ∧ codec.diagnose s = some why := by
  obtain ⟨allowed,run,issue⟩ := codec.diagnoseLossBy_found game canSave
    (choices := fun _ => actions) hit
  exact ⟨(game.permitted_fixed_iff actions run).mp allowed,run,issue⟩

end Gamelib.SaveCodec
