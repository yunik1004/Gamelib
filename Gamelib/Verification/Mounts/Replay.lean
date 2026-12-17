import Gamelib.Verification.Mounts.Basic
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Result
import Gamelib.Verification.ReplayAudit.Basic
import Gamelib.Verification.ReplayAudit.Timeline

/-! Inspect mount transitions on a replay or find a shortest failing path. -/

namespace Gamelib.MountPlan
variable {S A E I K D R C : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C)
variable (roots : S → List I) (game : System S A E)

/-- Check the opening assembly and every accepted transition. -/
def replayAudit : ReplayAudit S A E (MountChangeIssue I K R C) where
  initial s := (p.audit s).head?.map MountChangeIssue.before
  step s a out := (p.auditStep s a out).head?

theorem replayAudit_valid :
    p.replayAudit.Valid game ↔ (∀ s, game.Reachable s → p.audit s = []) ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → p.ValidStep s a out := by
  simp only [ReplayAudit.Valid,replayAudit,Option.map_eq_none_iff,List.head?_eq_none_iff,auditStep_iff]
  constructor
  · rintro ⟨initial,valid⟩
    refine ⟨?_,valid⟩
    intro s seen
    cases seen with
    | start => exact initial
    | next prev step => exact (valid _ prev _ _ step).2.1
  · exact fun h => ⟨h.1 _ .start,h.2⟩

theorem requireRoots_valid :
    (p.requireRoots roots).replayAudit.Valid game ↔ p.replayAudit.Valid game ∧
      ∀ s, game.Reachable s → ∀ i ∈ roots s, ((p.parts s).findPart i).isSome := by
  rw [replayAudit_valid,replayAudit_valid]
  simp only [ValidStep,requireRoots_audit]
  constructor
  · rintro ⟨states,steps⟩
    refine ⟨⟨fun s h => (states s h).1,?_⟩,fun s h => (states s h).2⟩
    intro s h a out step
    obtain ⟨before,after,pairs⟩ := steps s h a out step
    exact ⟨before.1,after.1,pairs⟩
  · rintro ⟨⟨states,steps⟩,present⟩
    refine ⟨fun s h => ⟨states s h,present s h⟩,?_⟩
    intro s h a out step
    obtain ⟨before,after,pairs⟩ := steps s h a out step
    exact ⟨⟨before,present s h⟩,⟨after,present _ (.next h step)⟩,pairs⟩

/-- Keep the complete opening audit and each accepted transition's full report.
A failing snapshot blocks comparisons on that transition, as in `auditStep`. -/
def fullAudit : ReplayAudit S A E (List (MountChangeIssue I K R C)) :=
  ReplayAudit.ofLists (fun s => (p.audit s).map .before) p.auditStep

/-- Keeping the first entry of each batch recovers the original replay audit. -/
theorem fullAudit_head : p.fullAudit.filterMap List.head? = p.replayAudit := by
  rw [fullAudit,ReplayAudit.ofLists_head]
  simp [replayAudit]

theorem fullAudit_valid : p.fullAudit.Valid game ↔ p.replayAudit.Valid game := by
  rw [fullAudit,ReplayAudit.ofLists_valid]
  simp [ReplayAudit.Valid,replayAudit]

/-- The selected audit passes exactly when the opening and every reachable
accepted transition have no matching entry in their complete reports. -/
theorem fullAudit_filterEach_valid {F : Type} (select : MountChangeIssue I K R C → Option F) :
    (p.fullAudit.filterEach select).Valid game ↔
      (∀ d ∈ p.audit game.initial, select (.before d) = none) ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ d ∈ p.auditStep s a out, select d = none := by
  rw [fullAudit,ReplayAudit.ofLists_filterEach,ReplayAudit.ofLists_valid]
  simp [List.filterMap_eq_nil_iff]

/-- Report the opening failure or the first failed accepted transition.
A rejected input ends the replay. -/
def diagnose (path : List A) : Option (MountChangeIssue I K R C) :=
  p.replayAudit.diagnose game path

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Find a shortest replay that exposes a mount problem, including depth zero. -/
def findIssue (actions : List A) (limit : Nat) : RouteResult A :=
  p.replayAudit.findIssue game actions limit

theorem findIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ (p.diagnose game path).isSome)
      limit (p.findIssue game actions limit) := by
  exact p.replayAudit.findIssue_spec game actions limit

/-- A shortest witness replays successfully. A nonempty witness ends
on the exact transition responsible for the reported issue. -/
theorem findIssue_last {actions : List A} {limit : Nat} {path : List A}
    (found : p.findIssue game actions limit = .found path) :
    (path = [] ∧ p.audit game.initial ≠ []) ∨
    ∃ setup a before out err, path = setup ++ [a] ∧ game.replay setup = some before ∧
      game.step before.state a = some out ∧ err ∈ p.auditStep before.state a out ∧
      p.diagnose game path = some err := by
  rcases p.replayAudit.findIssue_last game found with initial | later
  · exact .inl ⟨initial.1,by simpa [replayAudit] using initial.2⟩
  · obtain ⟨setup,a,before,out,err,eq,run,step,hit,first⟩ := later
    exact .inr ⟨setup,a,before,out,err,eq,run,step,List.mem_of_mem_head? hit,first⟩

theorem findIssue_unreachable {actions : List A} {limit : Nat}
    (clear : p.findIssue game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    (∀ s, game.Reachable s → p.audit s = []) ∧
    ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → p.ValidStep s a out := by
  exact (p.replayAudit_valid game).mp (p.replayAudit.findIssue_unreachable game clear covers)

end Gamelib.MountPlan
