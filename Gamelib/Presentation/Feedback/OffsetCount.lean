import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Grouping.Memo
import Gamelib.Presentation.Feedback.Alignment
import Gamelib.Presentation.Feedback.LagCount

/-! Count timing issues across a cue plan without building the pair report. -/

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (trace : Timeline Nat (Cue E C I))

private def countOffset (o : Offset) : Nat :=
  match plan.rulePair? o with
  | none => 1
  | some (a,b) => a.lagIssueCount b trace o.lag

private def offsetKey (o : Offset) := (o.source,o.target,o.lag.first,o.lag.last)

private theorem countOffset_congr (x y : Offset) (eq : offsetKey x = offsetKey y) :
    plan.countOffset trace x = plan.countOffset trace y := by
  obtain ⟨_,_,⟨_,_,_⟩⟩ := x
  obtain ⟨_,_,⟨_,_,_⟩⟩ := y
  simp only [offsetKey,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

/-- One count per offset in input order. Invalid rule indices contribute one issue.
Each valid offset counts all offending event pairs. Identical offsets share a
calculation but retain separate entries. -/
def offsetIssueCounts (offsets : List Offset) : List Nat :=
  let count := memoBy offsetKey offsets (plan.countOffset trace) (plan.countOffset_congr trace)
  offsets.map count.run

theorem offsetIssueCounts_eq (offsets : List Offset) :
    plan.offsetIssueCounts trace offsets =
      offsets.zipIdx.map fun (o,i) => (plan.reportOffset trace o i).length := by
  rw [offsetIssueCounts]
  simp only [memoBy_eq]
  calc
    _ = (offsets.zipIdx.map Prod.fst).map (plan.countOffset trace) := by rw [List.zipIdx_map_fst]
    _ = _ := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨o,i⟩ _
      cases h : plan.rulePair? o <;> simp [countOffset,reportOffset,h,CueRule.lagIssueCount_eq]

theorem offsetIssueCounts_append (xs ys : List Offset) :
    plan.offsetIssueCounts trace (xs ++ ys) =
      plan.offsetIssueCounts trace xs ++ plan.offsetIssueCounts trace ys := by
  simp only [offsetIssueCounts,memoBy_eq,List.map_append]

/-- Count the entries in the full offset report, including repeated offsets.
Check missing responses, deadlines and bindings separately with `issues`. -/
def offsetIssueCount (offsets : List Offset) : Nat :=
  (plan.offsetIssueCounts trace offsets).sum

private def offsetIssueCountTR (offsets : List Offset) : Nat :=
  sumBy id (plan.offsetIssueCounts trace offsets)

@[csimp] private theorem offsetIssueCount_fast : @offsetIssueCount = @offsetIssueCountTR := by
  funext E C I eqE eqC eqI plan trace offsets
  simp [offsetIssueCount,offsetIssueCountTR]

theorem offsetIssueCount_eq (offsets : List Offset) :
    plan.offsetIssueCount trace offsets = (plan.offsetIssues trace offsets).length := by
  simp only [offsetIssueCount,offsetIssueCounts_eq,offsetIssues,List.length_flatMap]

/-- Combine counts for two batches of offsets applied to the same recording. -/
theorem offsetIssueCount_append (xs ys : List Offset) :
    plan.offsetIssueCount trace (xs ++ ys) =
      plan.offsetIssueCount trace xs + plan.offsetIssueCount trace ys := by
  rw [offsetIssueCount,offsetIssueCounts_append,List.sum_append]
  rfl

theorem offsetIssueCount_eq_zero_iff (offsets : List Offset) :
    plan.offsetIssueCount trace offsets = 0 ↔ plan.offsetIssues trace offsets = [] := by
  rw [offsetIssueCount_eq,List.length_eq_zero_iff]

/-- Zero offset issues suffice only when the base cue plan accepts the recording. -/
theorem acceptsWithOffsets_iff_count (through : Nat) (offsets : List Offset) :
    plan.acceptsWithOffsets through trace offsets ↔
      plan.accepts through trace ∧ plan.offsetIssueCount trace offsets = 0 := by
  rw [offsetIssueCount_eq_zero_iff,← issues_iff,issuesWithOffsets_iff]

end Gamelib.CuePlan
