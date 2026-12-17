import Gamelib.Verification.CueWindow.Timing.Replay
import Gamelib.Verification.CostRoute

/-! Minimize elapsed ticks to failure with an optional input budget. -/

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

/-- Minimize elapsed ticks, including the failing tick. The limit caps
state expansions and does not bound the number of ticks or inputs.
Set simultaneous to search all diagnostics at the first failure. -/
def earliestIssue (actions : List A) (limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :=
  (program.timedMonitor game read closed accept simultaneous).cheapest monitorTicks actions Option.isNone limit

theorem earliestIssue_sound (actions : List A) (limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :
    match program.earliestIssue game read closed actions limit accept simultaneous with
    | .found d path => program.FailsAt game read closed actions path d accept simultaneous ∧
      ∀ other n, program.FailsAt game read closed actions other n accept simultaneous → d ≤ n
    | .unreachable => ∀ path n, ¬program.FailsAt game read closed actions path n accept simultaneous
    | .cutoff lower => ∀ path n, program.FailsAt game read closed actions path n accept simultaneous → lower ≤ n
    | .invalidCertificate => True := by
  let m := program.timedMonitor game read closed accept simultaneous
  have ok := (m.costSpec_iff monitorTicks actions Option.isNone _).mp
    (m.cheapest_sound monitorTicks actions Option.isNone limit)
  have spec := ok.transfer (program.timedMonitor_priced_iff game read closed accept simultaneous actions)
  unfold earliestIssue
  cases h : m.cheapest monitorTicks actions Option.isNone limit <;> rw [h] at spec <;> exact spec

/-- Minimize time to failure using at most maxInputs accepted inputs.
A pause consumes one input even if it advances no ticks. -/
def earliestIssueWithin (actions : List A) (maxInputs limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :=
  (program.timedMonitor game read closed accept simultaneous).cheapestWithin monitorTicks (fun _ _ _ => 1)
    maxInputs actions Option.isNone limit

theorem earliestIssueWithin_sound (actions : List A) (maxInputs limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :
    match program.earliestIssueWithin game read closed actions maxInputs limit accept simultaneous with
    | .found d path => (program.FailsAt game read closed actions path d accept simultaneous ∧ path.length ≤ maxInputs) ∧
      ∀ other n, program.FailsAt game read closed actions other n accept simultaneous ∧ other.length ≤ maxInputs → d ≤ n
    | .unreachable => ∀ path n, ¬(program.FailsAt game read closed actions path n accept simultaneous ∧
        path.length ≤ maxInputs)
    | .cutoff lower => ∀ path n, program.FailsAt game read closed actions path n accept simultaneous ∧
        path.length ≤ maxInputs → lower ≤ n
    | .invalidCertificate => True := by
  let m := program.timedMonitor game read closed accept simultaneous
  have spec := m.cheapestWithin_sound monitorTicks (fun _ _ _ => 1) maxInputs actions Option.isNone limit
  unfold earliestIssueWithin
  cases h : m.cheapestWithin monitorTicks (fun _ _ _ => 1) maxInputs actions Option.isNone limit <;>
    rw [h] at spec <;> simp only [System.within_steps_iff,m,timedMonitor_priced_iff] at spec ⊢ <;> exact spec

end CueProgram
end Gamelib
