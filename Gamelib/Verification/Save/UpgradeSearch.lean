import Gamelib.Verification.Save.Upgrade
import Gamelib.Verification.Reachability.Issues
import Gamelib.Verification.Reachability.Permitted

/-! Search the original game for a shortest route to a failed save upgrade. -/

namespace Gamelib.Migration

variable {S A E T B F D R : Type} [DecidableEq S] [DecidableEq T]
  (m : Migration S A E T B F) (source : SaveCodec S D) (target : SaveCodec T R)
  (old : System S A E) (canSave : S → Bool)

private def atCheckpoint (s : S) :=
  if canSave s then m.checkpointIssue? source target s else none

variable [Hashable S] [DecidableEq A]

/-- Search up to the inclusive input limit, starting at depth zero. States
where saving is disabled still offer inputs but skip the upgrade check. -/
def findCheckpointIssueBy (choices : S → List A) (limit : Nat) :=
  old.findStateIssueBy (m.atCheckpoint source target canSave) choices limit

/-- Search with the same list of candidate inputs at every state. -/
def findCheckpointIssue (actions : List A) (limit : Nat) :=
  m.findCheckpointIssueBy source target old canSave (fun _ => actions) limit

theorem findCheckpointIssueBy_sound (choices : S → List A) (limit : Nat) :
    RouteResult.Spec (fun path => old.Permitted choices old.initial path ∧
      ∃ out, old.replay path = some out ∧ canSave out.state ∧
        m.checkpointIssue? source target out.state ≠ none) limit
      (m.findCheckpointIssueBy source target old canSave choices limit).route := by
  apply RouteResult.Spec.transfer (old.findStateIssueBy_sound
    (m.atCheckpoint source target canSave) choices limit)
  intro path
  simp [System.ReachesBy,atCheckpoint,Option.isSome_iff_ne_none]

theorem findCheckpointIssue_sound (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, old.replay path = some out ∧ canSave out.state ∧
        m.checkpointIssue? source target out.state ≠ none) limit
      (m.findCheckpointIssue source target old canSave actions limit).route := by
  apply RouteResult.Spec.transfer (old.findStateIssue_sound
    (m.atCheckpoint source target canSave) actions limit)
  intro path
  simp [System.Reaches,atCheckpoint,Option.isSome_iff_ne_none]

theorem findCheckpointIssueBy_found {choices : S → List A} {limit : Nat} {path : List A}
    {s : S} {why : CheckpointIssue S D T R}
    (hit : m.findCheckpointIssueBy source target old canSave choices limit = .found path s why) :
    old.Permitted choices old.initial path ∧ old.endpoint old.initial path = some s ∧
      canSave s ∧ m.checkpointIssue? source target s = some why := by
  obtain ⟨run,issue⟩ := old.findStateIssueBy_found
    (m.atCheckpoint source target canSave) choices limit hit
  have spec := m.findCheckpointIssueBy_sound source target old canSave choices limit
  rw [hit,RouteReport.route] at spec
  exact ⟨spec.1.1,run,by simpa [atCheckpoint] using issue⟩

theorem findCheckpointIssue_found {actions : List A} {limit : Nat} {path : List A}
    {s : S} {why : CheckpointIssue S D T R}
    (hit : m.findCheckpointIssue source target old canSave actions limit = .found path s why) :
    (∀ a ∈ path, a ∈ actions) ∧ old.endpoint old.initial path = some s ∧
      canSave s ∧ m.checkpointIssue? source target s = some why := by
  obtain ⟨allowed,run,issue⟩ := m.findCheckpointIssueBy_found source target old canSave
    (choices := fun _ => actions) hit
  exact ⟨(old.permitted_fixed_iff actions run).mp allowed,run,issue⟩

theorem checkpoints_of_unreachableBy {choices : S → List A} {limit : Nat}
    (hit : m.findCheckpointIssueBy source target old canSave choices limit = .unreachable)
    (covers : ∀ s, old.Reachable s → ∀ a out, old.step s a = some out → a ∈ choices s) :
    ∀ s, old.Reachable s → canSave s → m.checkpointIssue? source target s = none := by
  intro s reach save
  have route := old.findStateIssueBy_route (m.atCheckpoint source target canSave) choices limit
  unfold findCheckpointIssueBy at hit
  rw [hit,RouteReport.route] at route
  have clear := old.findRouteBy_unreachable route.symm covers reach
  simpa [atCheckpoint,save] using clear

theorem checkpoints_of_unreachable {actions : List A} {limit : Nat}
    (hit : m.findCheckpointIssue source target old canSave actions limit = .unreachable)
    (covers : ∀ s, old.Reachable s → ∀ a out, old.step s a = some out → a ∈ actions) :
    ∀ s, old.Reachable s → canSave s → m.checkpointIssue? source target s = none :=
  m.checkpoints_of_unreachableBy source target old canSave (choices := fun _ => actions) hit covers

end Gamelib.Migration
