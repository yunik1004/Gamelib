import Gamelib.Verification.ReplayAudit.Inspect
import Gamelib.Verification.CueWindow.Timing.Earliest
import Gamelib.Verification.CueWindow.Timing.Frontier
import Gamelib.Verification.CueWindow.Timing.Replay

/-! Measure elapsed ticks and search for failures under time and input budgets. -/

namespace Gamelib.CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

/-- A batch diagnostic occurs exactly when a prefix ends on that failure. -/
theorem diagnose_failureTime (path : List A) (issue : CueBatchIssue E I) :
    ReplayAudit.firstSignal.diagnose (program.watchBatches game read closed) path = some issue ↔
      ∃ prior amount, prior <+: path ∧
        program.failureTime game read closed prior = some (amount,issue) := by
  rw [show ReplayAudit.firstSignal.diagnose (program.watchBatches game read closed) path =
      (program.firstFailureTime game read closed path).map TimedCueIssue.issue from
    (program.firstFailureTime_issue game read closed path).symm,Option.map_eq_some_iff]
  constructor
  · rintro ⟨hit,found,rfl⟩
    obtain ⟨prior,pre,_,run⟩ := (program.firstFailureTime_iff game read closed ..).mp found
    exact ⟨prior,hit.elapsed,pre,run⟩
  · rintro ⟨prior,amount,pre,run⟩
    exact ⟨⟨prior.length,amount,issue⟩,(program.firstFailureTime_iff game read closed ..).mpr
      ⟨prior,pre,rfl,run⟩,rfl⟩

end Gamelib.CueProgram
