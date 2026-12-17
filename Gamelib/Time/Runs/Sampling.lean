import Gamelib.Time.Runs.Merge

/-! Find runs of passing ticks with an optional interval classifier. -/

namespace Gamelib.Window

section
variable (sample : Nat → Bool) (classify : Window → Option Bool)

private def samplePieces (w : Window) : List Window :=
  match classify w with
  | some hit => if hit then [w] else []
  | none =>
    if h : w.start+1 < w.stop then
      let m := (w.start+w.stop)/2
      samplePieces ⟨w.start,m,by omega⟩ ++ samplePieces ⟨m,w.stop,by omega⟩
    else if sample w.start then [w] else []
termination_by w.stop - w.start
decreasing_by all_goals omega

variable (sound : ∀ w b, classify w = some b → ∀ t, w.active t → sample t = b)
include sound in
private theorem samplePieces_iff (w : Window) (t : Nat) :
    (∃ v ∈ samplePieces sample classify w, v.active t) ↔ w.active t ∧ sample t := by
  rw [samplePieces]
  cases h : classify w with
  | some b =>
    have same := sound w b h t
    cases b <;> simp <;> grind
  | none =>
    simp only
    split
    · simp only [List.mem_append,or_and_right,exists_or]
      rw [samplePieces_iff,samplePieces_iff]
      simp only [active,Bool.and_eq_true,decide_eq_true_eq]
      grind
    · have eq (on : w.active t) : t = w.start := by simp [active] at on; omega
      split <;> simp <;> grind
termination_by w.stop - w.start
decreasing_by all_goals omega

/-- Find maximal runs of passing ticks. A classifier can decide an entire
window or return none to split it. Unresolved single ticks use the sample. -/
def sampleRuns (w : Window) := runs (samplePieces sample classify w)

include sound in
theorem sampleRuns_spec (w : Window) :
    (sampleRuns sample classify w).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ v ∈ sampleRuns sample classify w, v.active t) ↔ w.active t ∧ sample t :=
  ⟨(runs_spec _).1,fun t => ((runs_spec _).2 t).trans (samplePieces_iff sample classify sound w t)⟩

end

end Gamelib.Window
