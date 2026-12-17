import Gamelib.Interaction.Layout.Moving.Geometry
import Gamelib.Interaction.Layout.Scan

/-! Check proposed placements and report failures in booking order. -/

namespace Gamelib.MovingLayout

variable {I T C : Type} (layout : MovingLayout I T C)

/-- One permitted path per occurrence, entirely inside the safe area while
active, with no pixel shared by two notices at any tick. -/
def Valid (items : List (Booking I T)) (plan : List (Booking I T × C)) :=
  plan.map Prod.fst = items ∧
  (∀ e ∈ plan, e.2 ∈ layout.options e.1 ∧
    ∀ t, e.1.slot.active t → layout.safe.fits (layout.frameAt e t)) ∧
  plan.Pairwise (fun a b => ∀ t p, ¬layout.Shared a b t p)

/-- List safe placements for one booking in the original option order. -/
def choices := Assignment.choices layout.options layout.fits

theorem mem_choices (item : Booking I T) (slot : C) :
    (item,slot) ∈ layout.choices item ↔ slot ∈ layout.options item ∧ layout.fits (item,slot) :=
  Assignment.mem_choices layout.options layout.fits item slot

theorem assignmentValid_iff (items : List (Booking I T)) (plan : List (Booking I T × C)) :
    Assignment.Valid layout.clear (items.map layout.choices) plan ↔ layout.Valid items plan := by
  simp only [Assignment.Valid,choices,Assignment.picks_choices,clear_iff,fits_iff,Valid,and_assoc]

theorem clear_of_stop_le_start (a b : Booking I T × C)
    (apart : a.1.slot.stop ≤ b.1.slot.start) : layout.clear a b := by
  apply (layout.clear_iff a b).mpr
  rintro t p ⟨ha,hb,_⟩
  simp [Window.active] at ha hb
  omega

/-- Validate one proposed path choice per booking. -/
def check [DecidableEq C] (items : List (Booking I T)) (slots : List C) :=
  LayoutScan.check layout.clear layout.options layout.fits items slots layout.clear_of_stop_le_start

/-- Diagnose a proposed placement by zero-based occurrence index.
An unavailable choice is absent from the booking's options. A rejected
choice fails the safe-area check. Incompatible choices share a pixel. -/
def issues [DecidableEq C] (items : List (Booking I T)) (slots : List C) :=
  LayoutScan.issues layout.clear layout.options layout.fits items slots layout.clear_of_stop_le_start

theorem mem_issues [DecidableEq C] (items : List (Booking I T)) (slots : List C)
    (issue : Assignment.ChoiceIssue) :
    issue ∈ layout.issues items slots ↔
      Assignment.ChoiceIssue.Applies layout.clear layout.options layout.fits items slots issue :=
  Assignment.mem_choiceIssues layout.clear layout.options layout.fits items slots issue

theorem issues_eq_nil_iff [DecidableEq C] (items : List (Booking I T)) (slots : List C) :
    layout.issues items slots = [] ↔ layout.check items slots :=
  Assignment.choiceIssues_eq_nil_iff layout.clear layout.options layout.fits items slots

/-- Return the first issue in diagnostic order without collecting the others.
For collisions, the order follows booking indices, regardless of collision time. -/
def firstIssue? [DecidableEq C] (items : List (Booking I T)) (slots : List C) :=
  LayoutScan.firstIssue? layout.clear layout.options layout.fits items slots layout.clear_of_stop_le_start

theorem firstIssue?_eq [DecidableEq C] (items : List (Booking I T)) (slots : List C) :
    layout.firstIssue? items slots = (layout.issues items slots).head? :=
  Assignment.firstChoiceIssue?_eq layout.clear layout.options layout.fits items slots

theorem firstIssue?_eq_none_iff [DecidableEq C] (items : List (Booking I T)) (slots : List C) :
    layout.firstIssue? items slots = none ↔ layout.check items slots :=
  Assignment.firstChoiceIssue?_eq_none_iff layout.clear layout.options layout.fits items slots

theorem check_iff [DecidableEq C] (items : List (Booking I T)) (slots : List C) :
    layout.check items slots ↔
      items.length = slots.length ∧ layout.Valid items (items.zip slots) := by
  rw [check,LayoutScan.check,Assignment.checkChoices_iff,← assignmentValid_iff]
  rfl

end Gamelib.MovingLayout
