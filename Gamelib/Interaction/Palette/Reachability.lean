import Gamelib.Interaction.Palette.Basic
import Gamelib.Verification.Reachability.Issues

/-! Find a shortest input sequence that exposes a contrast problem in a changing UI. -/

namespace Gamelib.Palette

variable {S A E R : Type} [DecidableEq S] [Hashable S] [DecidableEq A]
  (palette : S → Palette R) (colors : S → R → RGB) (game : System S A E)

/-- Search from the opening state through the inclusive input limit.
Both the declared pairs and displayed colors may change with state. At a shortest
failing state, return the first failed, uncertain or invalid pair in declaration order. -/
def findIssueBy (choices : S → List A) (limit : Nat) : RouteReport S A (Issue R) :=
  game.findStateIssueBy (fun s => (palette s).firstIssue? (colors s)) choices limit

/-- Check the same list of candidate inputs at every state. -/
def findIssue (actions : List A) (limit : Nat) : RouteReport S A (Issue R) :=
  findIssueBy palette colors game (fun _ => actions) limit

omit [DecidableEq S] [Hashable S] in
private theorem hasIssue (s : S) :
    ((palette s).firstIssue? (colors s)).isSome = !((palette s).issues (colors s)).isEmpty := by
  have eq := (palette s).firstIssue?_eq_none_iff (colors s)
  cases h : (palette s).firstIssue? (colors s) <;>
    cases e : (palette s).issues (colors s) <;> simp_all

theorem findIssueBy_sound (choices : S → List A) (limit : Nat) :
    RouteResult.Spec (game.ReachesBy choices (fun s => !((palette s).issues (colors s)).isEmpty))
      limit (findIssueBy palette colors game choices limit).route := by
  simpa only [findIssueBy,hasIssue] using game.findStateIssueBy_sound
    (fun s => (palette s).firstIssue? (colors s)) choices limit

theorem findIssue_sound (actions : List A) (limit : Nat) :
    game.RouteSpec actions limit (fun s => !((palette s).issues (colors s)).isEmpty)
      (findIssue palette colors game actions limit).route := by
  simpa only [findIssue,findIssueBy,System.findStateIssue,hasIssue] using game.findStateIssue_sound
    (fun s => (palette s).firstIssue? (colors s)) actions limit

/-- The path replays to the reported state. Its first issue names the exact row
in that state's palette, even if other states declare different requirements. -/
theorem findIssueBy_found {choices : S → List A} {limit : Nat} {path : List A}
    {s : S} {issue : Issue R}
    (hit : findIssueBy palette colors game choices limit = .found path s issue) :
    game.endpoint game.initial path = some s ∧
      (palette s).firstIssue? (colors s) = some issue ∧
      (palette s).pairs[issue.pairIndex]? = some (issue.left,issue.right,issue.minimum) ∧
      SRGB.contrast (colors s issue.left) (colors s issue.right) issue.minimum
        (palette s).iterations = issue.verdict ∧ issue.verdict ≠ .pass := by
  obtain ⟨run,first⟩ := game.findStateIssueBy_found
    (fun s => (palette s).firstIssue? (colors s)) choices limit hit
  have mem := ((palette s).firstIssue?_eq_some_iff (colors s) issue).mp first
  exact ⟨run,first,((palette s).mem_indexedIssues (colors s) issue).mp mem.1⟩

theorem findIssue_found {actions : List A} {limit : Nat} {path : List A}
    {s : S} {issue : Issue R}
    (hit : findIssue palette colors game actions limit = .found path s issue) :
    game.endpoint game.initial path = some s ∧
      (palette s).firstIssue? (colors s) = some issue ∧
      (palette s).pairs[issue.pairIndex]? = some (issue.left,issue.right,issue.minimum) ∧
      SRGB.contrast (colors s issue.left) (colors s issue.right) issue.minimum
        (palette s).iterations = issue.verdict ∧ issue.verdict ≠ .pass :=
  findIssueBy_found palette colors game (choices := fun _ => actions) hit

/-- Exhaustive exclusion covers every reachable state if the supplied choices
include every input accepted there. A cutoff alone does not establish this. -/
theorem passes_of_unreachableBy {choices : S → List A} {limit : Nat}
    (clear : findIssueBy palette colors game choices limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ choices s) :
    ∀ s, game.Reachable s → ∀ a b r, (a,b,r) ∈ (palette s).pairs →
      SRGB.contrast (colors s a) (colors s b) r (palette s).iterations = .pass := by
  intro s reach
  have route := game.findStateIssueBy_route
    (fun s => (palette s).firstIssue? (colors s)) choices limit
  unfold findIssueBy at clear
  rw [clear,RouteReport.route] at route
  have ok := game.findRouteBy_unreachable route.symm covers reach
  rw [← issues_empty_iff,← firstIssue?_eq_none_iff]
  simpa using ok

theorem passes_of_unreachable {actions : List A} {limit : Nat}
    (clear : findIssue palette colors game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    ∀ s, game.Reachable s → ∀ a b r, (a,b,r) ∈ (palette s).pairs →
      SRGB.contrast (colors s a) (colors s b) r (palette s).iterations = .pass :=
  passes_of_unreachableBy palette colors game (choices := fun _ => actions) clear covers

end Gamelib.Palette
