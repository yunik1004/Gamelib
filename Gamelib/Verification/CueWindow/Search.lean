import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.CueWindow.Monitor
import Gamelib.Verification.Observation.Coverage
import Gamelib.Verification.Reachability.Result
import Gamelib.Verification.ReplayAudit.Basic

/-! Search for the shortest failing input sequence and check batch monitor validity. -/

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → CueTick E K C I)
  (closed : S → Bool)

private def issue (_ : S × List (CueWindow E K C I)) (_ : A)
    (out : Option (Change (S × List (CueWindow E K C I)) (CueTickIssue E I))) :=
  out.bind fun result => result.signals.head?

def diagnoseTicks (path : List A) : Option (CueTickIssue E I) :=
  (program.watch game read closed).firstInputIssue issue (game.initial,[]) path

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

def findTickIssue (actions : List A) (limit : Nat) : RouteResult A :=
  (program.watch game read closed).findInputIssue issue actions limit

theorem findTickIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      (program.diagnoseTicks game read closed path).isSome)
      limit (program.findTickIssue game read closed actions limit) :=
  (program.watch game read closed).findInputIssue_sound issue actions limit

theorem findTickIssue_unreachable {actions : List A} {limit : Nat}
    (clear : program.findTickIssue game read closed actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s : S} {windows : List (CueWindow E K C I)}
    (seen : (program.watch game read closed).Reachable (s,windows))
    {a : A} {out : Change S F} (step : game.step s a = some out) :
    (read s a out).check windows program (closed out.state) = none := by
  let m := program.watch game read closed
  have projected {x} (h : m.Reachable x) : game.Reachable x.1 := by
    induction h with
    | start => exact .start
    | @next x b c prev hit ih =>
      cases orig : game.step x.1 b with
      | none => simp [m,watch,orig] at hit
      | some next =>
        simp [m,watch,orig] at hit
        subst c
        exact .next ih orig
  have all : ∀ x, m.Reachable x → ∀ b c, m.step x b = some c → b ∈ actions := by
    intro x h b c hit
    cases orig : game.step x.1 b with
    | none => simp [m,watch,orig] at hit
    | some next => exact covers _ (projected h) _ _ orig
  let tick := read s a out
  have h : m.step (s,windows) a =
      some ⟨(out.state,tick.retain windows program),(tick.check windows program (closed out.state)).toList⟩ := by
    simp [m,watch,step,tick]
  have ok := m.findInputIssue_unreachable issue clear all seen h
  simpa [issue,tick] using ok

end CueProgram
end Gamelib

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I)
variable (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

/-- Absence of failure signals is equivalent to successful processing of
every batch from a reachable monitor state. -/
theorem watchBatches_valid :
    ReplayAudit.firstSignal.Valid (program.watchBatches game read closed) ↔
      ∀ s previous, (program.watchBatches game read closed).Reachable (s,some previous) →
        ∀ a out, game.step s a = some out →
          ∃ next, program.runTicks previous (read s a out) (closed out.state) = .ok next := by
  rw [ReplayAudit.firstSignal_valid]
  constructor
  · intro valid s previous seen a out step
    cases result : program.runTicks previous (read s a out) (closed out.state) with
    | ok next => exact ⟨next,rfl⟩
    | error issue =>
      have bad := valid _ seen a ⟨(out.state,none),[issue]⟩
        (by simp [watchBatches,step,result])
      contradiction
  · rintro valid ⟨s,state⟩ seen a out hit
    cases state with
    | none => simp [watchBatches] at hit
    | some previous =>
      cases step : game.step s a with
      | none => simp [watchBatches,step] at hit
      | some c =>
        obtain ⟨next,ok⟩ := valid s previous seen a c step
        simp [watchBatches,step,ok] at hit
        subst out
        rfl

end CueProgram
end Gamelib
