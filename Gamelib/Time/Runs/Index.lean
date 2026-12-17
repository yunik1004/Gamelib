import Gamelib.Time.Runs.Difference
import Gamelib.Time.Runs.Seek

/-! Clip, complement and subtract indexed schedules inside a review window. -/

namespace Gamelib.Window

private theorem overlapping_iff (xs : List Window) (w : Window) {t : Nat} (hit : w.active t) :
    (∃ v ∈ (prepareRuns xs).overlapping w, v.active t) ↔ ∃ v ∈ xs, v.active t := by
  rw [prepareRuns_overlapping,w.active_filter_overlap _ hit,(runs_spec xs).2]

/-- Return the portion of each overlapping run inside the query. -/
def RunIndex.clipRuns (idx : RunIndex) (w : Window) := w.clipRuns (idx.overlapping w)

theorem prepareRuns_clipRuns (xs : List Window) (w : Window) :
    (prepareRuns xs).clipRuns w = w.clipRuns xs := by
  unfold RunIndex.clipRuns
  apply eq_of_separated (w.clipRuns_spec _).1 (w.clipRuns_spec xs).1
  intro t
  rw [(w.clipRuns_spec _).2,(w.clipRuns_spec xs).2]
  by_cases hit : w.active t
  · rw [overlapping_iff xs w hit]
  · simp [hit]

/-- Maximal intervals in the query outside the indexed coverage. -/
def RunIndex.gaps (idx : RunIndex) (w : Window) := w.gaps (idx.overlapping w)

theorem prepareRuns_gaps (xs : List Window) (w : Window) :
    (prepareRuns xs).gaps w = w.gaps xs := by
  unfold RunIndex.gaps
  apply eq_of_separated (w.gaps_spec _).1 (w.gaps_spec xs).1
  intro t
  rw [(w.gaps_spec _).2,(w.gaps_spec xs).2]
  by_cases hit : w.active t
  · rw [overlapping_iff xs w hit]
  · simp [hit]

/-- Inside the query, keep only time covered by the first schedule. -/
def RunIndex.subtractRuns (left right : RunIndex) (w : Window) :=
  w.subtractRuns (left.overlapping w) (right.overlapping w)

theorem prepareRuns_subtractRuns (xs ys : List Window) (w : Window) :
    (prepareRuns xs).subtractRuns (prepareRuns ys) w = w.subtractRuns xs ys := by
  unfold RunIndex.subtractRuns
  apply eq_of_separated (w.subtractRuns_spec _ _).1 (w.subtractRuns_spec xs ys).1
  intro t
  rw [(w.subtractRuns_spec _ _).2,(w.subtractRuns_spec xs ys).2]
  by_cases hit : w.active t
  · rw [overlapping_iff xs w hit,overlapping_iff ys w hit]
  · simp [hit]

end Gamelib.Window
