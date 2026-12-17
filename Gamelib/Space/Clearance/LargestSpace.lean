import Gamelib.Space.Clearance.Free
import Gamelib.Space.Clearance.Largest

namespace Gamelib.Rect

/-- A blocker-free frame passes the point test at every pixel and conversely. -/
theorem clear_iff (view : Rect) (blockers : List Rect) (area : Rect) :
    view.clear blockers area ↔ view.fits area ∧
      ∀ pt, area.contains pt → blockers.all fun b => !b.contains pt := by
  simp only [clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · exact fun ⟨fit,free⟩ => ⟨fit,fun _ inside b mem hit => free b mem (shared inside hit)⟩
  · rintro ⟨fit,pass⟩
    refine ⟨fit,fun b mem hit => ?_⟩
    obtain ⟨pt,inside,blocked⟩ := (overlaps_iff ..).mp hit
    exact pass pt inside b mem blocked

/-- Largest positive integer scale of a free rectangle with the given base
dimensions. Ties use `findSpace` order at that scale. No pixel scan is needed. -/
def largestSpace (view : Rect) (blockers : List Rect) (base : Point2) :=
  view.largestPatchWith base (view.findSpace blockers)

theorem largestSpace_spec (view : Rect) (blockers : List Rect) (base : Point2) :
    LargestSpec base (fun size area =>
      area.width = size.1 ∧ area.height = size.2 ∧ view.clear blockers area)
      (view.largestSpace blockers base) := by
  simp only [clear_iff]
  apply view.largestPatchWith_spec base (fun pt => blockers.all fun b => !b.contains pt)
  intro size
  cases found : view.findSpace blockers size with
  | some r =>
    obtain ⟨w,h,ok⟩ := findSpace_sound found
    exact ⟨w,h,(clear_iff ..).mp ok⟩
  | none =>
    rintro r ⟨w,h,pass⟩
    have hit := (view.findSpace_iff blockers size).mpr ⟨r,w,h,(clear_iff ..).mpr pass⟩
    simp [found] at hit

end Gamelib.Rect
