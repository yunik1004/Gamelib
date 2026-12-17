import Gamelib.Time.Runs.Gaps
import Gamelib.Time.Runs.Intersection

/-! Subtract one schedule from another inside a review window. -/

namespace Gamelib.Window

/-- Maximal intervals inside the query covered by the first input and absent
from the second. Input order and duplicate windows do not affect coverage. -/
def subtractRuns (w : Window) (xs ys : List Window) : List Window :=
  commonRuns xs (w.gaps ys)

theorem subtractRuns_spec (w : Window) (xs ys : List Window) :
    (w.subtractRuns xs ys).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ v ∈ w.subtractRuns xs ys, v.active t) ↔
      w.active t ∧ (∃ v ∈ xs, v.active t) ∧ ¬∃ v ∈ ys, v.active t := by
  refine ⟨commonRuns_separated ..,fun t => ?_⟩
  rw [subtractRuns,commonRuns_iff,(w.gaps_spec ys).2]
  exact and_left_comm

@[simp] theorem subtractRuns_self (w : Window) (xs : List Window) :
    w.subtractRuns xs xs = [] := by
  apply eq_of_separated (w.subtractRuns_spec xs xs).1 (by simp)
  intro t
  rw [(w.subtractRuns_spec xs xs).2]
  simp

@[simp] theorem subtractRuns_nil (w : Window) (xs : List Window) :
    w.subtractRuns xs [] = w.clipRuns xs := by
  apply eq_of_separated (w.subtractRuns_spec xs []).1 (w.clipRuns_spec xs).1
  intro t
  rw [(w.subtractRuns_spec xs []).2,(w.clipRuns_spec xs).2]
  simp

@[simp] theorem nil_subtractRuns (w : Window) (ys : List Window) :
    w.subtractRuns [] ys = [] := by simp [subtractRuns]

@[simp] theorem gaps_gaps (w : Window) (xs : List Window) :
    w.gaps (w.gaps xs) = w.clipRuns xs := by
  apply eq_of_separated (w.gaps_spec _).1 (w.clipRuns_spec _).1
  intro t
  rw [(w.gaps_spec _).2,(w.gaps_spec xs).2,(w.clipRuns_spec xs).2]
  by_cases h : w.active t <;> simp [h]

private def subtractRunsFast (w : Window) (xs ys : List Window) :=
  if ys.isEmpty then w.clipRuns xs else
    let kept := xs.filter w.overlap
    if kept.isEmpty then [] else commonRuns kept (w.gaps ys)

@[csimp] private theorem subtractRuns_fast : subtractRuns = subtractRunsFast := by
  funext w xs ys
  have eq : w.subtractRuns xs ys = w.subtractRuns (xs.filter w.overlap) ys := by
    apply eq_of_separated (w.subtractRuns_spec xs ys).1 (w.subtractRuns_spec _ ys).1
    intro t
    rw [(w.subtractRuns_spec xs ys).2,(w.subtractRuns_spec _ ys).2]
    by_cases hit : w.active t
    · rw [w.active_filter_overlap xs hit]
    · simp [hit]
  unfold subtractRunsFast
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h,subtractRuns_nil]
  · rw [eq]
    dsimp only
    split
    · rename_i h
      rw [List.isEmpty_iff.mp h,nil_subtractRuns]
    · rfl

end Gamelib.Window
