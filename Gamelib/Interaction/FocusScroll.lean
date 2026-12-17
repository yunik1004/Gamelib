import Gamelib.Interaction.FocusScroll.Basic
import Gamelib.Verification.Reachability.Issues

/-! Diagnose controller paths and search for a focus target hidden at every offset. -/

namespace Gamelib
namespace FocusScroll

variable {I S P A K E : Type} [DecidableEq I]
  (layout : FocusScroll S I) (panel : Panel I S P A)
variable (ui : System (S × I) K E) (keys : List K)

/-- A successful controller replay whose final target cannot be fully displayed. -/
def FailsAfter (path : List K) : Prop :=
  (∀ k ∈ path, k ∈ keys) ∧ ∃ out, ui.replay path = some out ∧ ¬layout.CanShow panel out.state

/-- Replay the keys and report the final state, widget and reason for a display failure.
Rejected replays and displayable endpoints both return none. -/
def diagnose (path : List K) : Option ((S × I) × ScrollIssue) := do
  let out ← ui.replay path
  match layout.resolve panel out.state (0,0) with
  | .ok _ => none
  | .error why => some (out.state,why)

theorem diagnose_iff (path : List K) :
    (layout.diagnose panel ui path).isSome ↔
      ∃ out, ui.replay path = some out ∧ ¬layout.CanShow panel out.state := by
  unfold diagnose
  cases h : ui.replay path with
  | none => simp
  | some out =>
    simp only [Option.some.injEq,exists_eq_left',← layout.resolve_iff panel _ (0,0)]
    cases e : layout.resolve panel out.state (0,0) <;> simp [Except.toOption,e]

variable [DecidableEq S] [Hashable S] [Hashable I] [DecidableEq K]

/-- Search controller states without enumerating pixel offsets. -/
def findIssue (limit : Nat) : RouteResult K :=
  ui.findRoute keys limit fun st => (layout.resolve panel st (0,0)).toOption.isNone

theorem findIssue_sound (limit : Nat) :
    RouteResult.Spec (layout.FailsAfter panel ui keys) limit (layout.findIssue panel ui keys limit) := by
  apply RouteResult.Spec.transfer (ui.findRoute_sound (actions := keys) (limit := limit)
    (goal := fun st => (layout.resolve panel st (0,0)).toOption.isNone) rfl)
  intro path
  simp only [System.Reaches,FailsAfter,← layout.resolve_iff panel _ (0,0)]
  simp

private def issueAt (st : S × I) : Option ScrollIssue :=
  match layout.resolve panel st (0,0) with
  | .error why => some why
  | .ok _ => none

/-- Search for a shortest failing controller path and include its final state,
focused widget and display failure in the same report. -/
def findIssueReport (limit : Nat) : RouteReport (S × I) K ScrollIssue :=
  ui.findStateIssue (layout.issueAt panel) keys limit

theorem findIssueReport_route (limit : Nat) :
    (layout.findIssueReport panel ui keys limit).route =
      layout.findIssue panel ui keys limit := by
  have check : (fun st => (layout.issueAt panel st).isSome) =
      (fun st => (layout.resolve panel st (0,0)).toOption.isNone) := by
    funext st
    unfold issueAt
    cases layout.resolve panel st (0,0) <;> rfl
  rw [findIssueReport,System.findStateIssue_route,check,findIssue]

theorem findIssueReport_sound (limit : Nat) :
    RouteResult.Spec (layout.FailsAfter panel ui keys) limit
      (layout.findIssueReport panel ui keys limit).route := by
  rw [findIssueReport_route]
  exact layout.findIssue_sound panel ui keys limit

theorem findIssueReport_found {limit : Nat} {path : List K} {st : S × I} {why : ScrollIssue}
    (hit : layout.findIssueReport panel ui keys limit = .found path st why) :
    layout.diagnose panel ui path = some (st,why) := by
  obtain ⟨endpoint,cause⟩ := ui.findStateIssue_found (layout.issueAt panel) keys limit hit
  rw [System.endpoint_eq] at endpoint
  obtain ⟨out,run,rfl⟩ := Option.map_eq_some_iff.mp endpoint
  unfold diagnose System.replay
  rw [run]
  unfold issueAt at cause
  cases h : layout.resolve panel out.state (0,0) <;> simp [h] at cause ⊢
  exact cause

end FocusScroll
end Gamelib
