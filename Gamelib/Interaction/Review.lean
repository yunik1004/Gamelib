import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.Consumption
import Gamelib.Interaction.TimingAudit

/-! Judge a complete input recording against a chart and per-key timing limits. -/

namespace Gamelib.InputCue
variable {K : Type}

/-- Last tick at which a press or rest can affect its judgment. -/
def cueEnd : InputCue K → Nat
  | .press p => p.stop
  | .rest _ s => s.last

/-- A complete recording includes every prompt deadline, rest endpoint and input event. -/
def reviewEnd (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K)) : Nat :=
  (0 :: (cs.map cueEnd ++ events.map (·.atTime))).max (by simp)

/-- Compute the chart and recording endpoints independently. -/
theorem reviewEnd_eq (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K)) :
    reviewEnd cs events = max (reviewEnd cs []) (reviewEnd [] events) := by
  apply Nat.le_antisymm
  · rw [reviewEnd,List.max_le_iff]
    intro n mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.zero_le _
    rcases List.mem_append.mp mem with m | m
    · exact Nat.le_trans (List.le_max_of_mem (by simpa [reviewEnd] using
        (show n ∈ 0 :: cs.map cueEnd from List.mem_cons_of_mem _ m))) (Nat.le_max_left _ _)
    · exact Nat.le_trans (List.le_max_of_mem (List.mem_cons_of_mem _ m)) (Nat.le_max_right _ _)
  · unfold reviewEnd
    rw [Nat.max_le,List.max_le_iff,List.max_le_iff]
    constructor <;> intro n mem <;> apply List.le_max_of_mem <;> simp at mem ⊢ <;> grind

variable [DecidableEq K]

structure RecordingReport (K : Type) where
  judgments : Judgments K
  issues : List (K × Timing.Issue)

def RecordingReport.passed (r : RecordingReport K) : Bool :=
  r.issues.isEmpty && r.judgments.unused.isEmpty &&
    r.judgments.results.all (·.1 == Judgment.hit)

/-- Judge the complete recording, including extra presses after the last prompt. -/
def review (timing : K → Timing) (cs : List (InputCue K))
    (events : Timeline Nat (KeyChange K)) : RecordingReport K :=
  ⟨judge cs events (reviewEnd cs events), Timing.audit timing events⟩

theorem review_passed_iff (timing : K → Timing) (cs : List (InputCue K))
    (events : Timeline Nat (KeyChange K)) :
    (review timing cs events).passed ↔
      Timing.Valid timing events ∧
      (judge cs events (reviewEnd cs events)).unused = [] ∧
      ∀ r ∈ (judge cs events (reviewEnd cs events)).results, r.1 = .hit := by
  simp [review,RecordingReport.passed,Timing.audit_iff,and_assoc]

end Gamelib.InputCue
