import Gamelib.Verification.CueWindow.Monitor
import Gamelib.Verification.LoopRoute

/-! Detect pauses that leave pending feedback windows open without advancing time. -/

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

/-- Restrict the repeating part of a batch replay to open, tickless
transitions with at least one outstanding response window. -/
def stallStep (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
    (closed : S → Bool) (current : S × Option (List (CueWindow E K C I))) (a : A)
    (_ : Change (S × Option (List (CueWindow E K C I))) (CueBatchIssue E I)) : Bool :=
  current.2.any (fun ws => !ws.isEmpty) &&
    (game.step current.1 a).any (fun c => !closed c.state && (read current.1 a c).isEmpty)

theorem stall_step_iff (s : S) (windows : List (CueWindow E K C I)) (a : A) (out) :
    ((program.watchBatches game read closed).loopSteps (stallStep game read closed)).step
      (s,some windows) a = some out ↔
    windows ≠ [] ∧ ∃ c, game.step s a = some c ∧ closed c.state = false ∧
      read s a c = [] ∧ out = ⟨(c.state,some windows),[]⟩ := by
  cases h : game.step s a with
  | none => simp [System.loopSteps,watchBatches,h]
  | some c =>
    cases finish : closed c.state <;> cases ticks : read s a c <;>
      simp [System.loopSteps,watchBatches,stallStep,h,finish,ticks,Option.filter,runTicks] <;> grind

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

/-- Find a repeatable pause while feedback deadlines are pending. -/
def findStall (actions : List A) (limit : Nat) :=
  (program.watchBatches game read closed).findLoop (stallStep game read closed) actions limit

theorem findStall_sound (actions : List A) (limit : Nat) :
    LoopResult.Spec ((program.watchBatches game read closed).Loops
      (stallStep game read closed) actions) limit (program.findStall game read closed actions limit) :=
  System.findLoop_sound ..

/-- Find the shortest replay exceeding a cap on consecutive tickless
inputs while feedback windows remain open. -/
def findStallOver (actions : List A) (cap limit : Nat) :=
  (program.watchBatches game read closed).findRunOver (stallStep game read closed) actions cap limit

theorem findStallOver_sound (actions : List A) (cap limit : Nat) :
    RouteResult.Spec ((program.watchBatches game read closed).ExceedsRun
      (stallStep game read closed) actions cap) limit
      (program.findStallOver game read closed actions cap limit) :=
  System.findRunOver_sound ..

/-- Maximize consecutive open, tickless inputs with pending windows.
A repeatable pause gives an unbounded result. -/
def longestStall (actions : List A) (limit : Nat) :=
  (program.watchBatches game read closed).longestRun (stallStep game read closed) actions limit

theorem longestStall_sound (actions : List A) (limit : Nat) :
    (program.watchBatches game read closed).RunSpec (stallStep game read closed) actions
      (program.longestStall game read closed actions limit) :=
  System.longestRun_sound ..

end CueProgram
end Gamelib
