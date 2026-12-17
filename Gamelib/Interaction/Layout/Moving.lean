import Gamelib.Interaction.Layout.Moving.Validation
import Gamelib.Verification.Assignment.Choices
import Gamelib.Interaction.Layout.Search

/-! Find a complete placement or isolate an inclusion-minimal conflict. -/

namespace Gamelib.MovingLayout

variable {I T C : Type} (layout : MovingLayout I T C)

/-- Choose paths for all occurrences in input order or return none if no complete plan fits. -/
def place (items : List (Booking I T)) : Option (List (Booking I T × C)) :=
  LayoutSearch.place layout.clear layout.choices items layout.clear_of_stop_le_start

theorem place_valid {items : List (Booking I T)} {plan : List (Booking I T × C)}
    (h : layout.place items = some plan) : layout.Valid items plan :=
  (layout.assignmentValid_iff ..).mp (Assignment.solve_valid _ h)

theorem place_check [DecidableEq C] {items : List (Booking I T)} {plan : List (Booking I T × C)}
    (h : layout.place items = some plan) : layout.check items (plan.map Prod.snd) :=
  Assignment.solve_checkChoices layout.clear layout.options layout.fits h

theorem place_none_iff (items : List (Booking I T)) :
    layout.place items = none ↔ ¬∃ plan, layout.Valid items plan := by
  simp only [place,LayoutSearch.place,BookingSearch.place,Assignment.solve_none_iff,assignmentValid_iff,not_exists]

/-- Isolate an inclusion-minimal set of bookings that cannot fit together. -/
def conflict (items : List (Booking I T)) :=
  LayoutSearch.conflict layout.clear layout.choices items layout.clear_of_stop_le_start

theorem conflict_none_iff (items : List (Booking I T)) :
    layout.conflict items = none ↔ ∃ plan, layout.Valid items plan := by
  simp only [conflict,LayoutSearch.conflict,BookingSearch.conflict,Assignment.conflict_none_iff,Assignment.Feasible,assignmentValid_iff]

theorem conflict_minimal {items core : List (Booking I T)}
    (h : layout.conflict items = some core) :
    core.Sublist items ∧ (¬∃ plan, layout.Valid core plan) ∧
      ∀ xs, xs.Sublist core → xs.length < core.length → ∃ plan, layout.Valid xs plan := by
  simpa only [Assignment.Feasible,assignmentValid_iff] using
    Assignment.conflict_minimal layout.clear layout.choices h

/-- Return the first complete placement or an inclusion-minimal conflict.
Reuse the initial search result on success. -/
def placeOrConflict (items : List (Booking I T)) :
    Except (List (Booking I T)) (List (Booking I T × C)) :=
  LayoutSearch.placeOrConflict layout.clear layout.choices items layout.clear_of_stop_le_start

theorem placeOrConflict_spec (items : List (Booking I T)) :
    match layout.placeOrConflict items with
    | .ok plan => layout.place items = some plan ∧ layout.conflict items = none
    | .error core => layout.place items = none ∧ layout.conflict items = some core := by
  unfold placeOrConflict LayoutSearch.placeOrConflict BookingSearch.placeOrConflict
  refine Assignment.solveOrConflict_elim layout.clear layout.choices items ?_ ?_ <;>
    exact fun _ h c => ⟨h,c⟩

end Gamelib.MovingLayout
