import Gamelib.Space.Rect
import Gamelib.Time.Schedule.Booking

/-! Check frame bounds and collisions for fixed notices. -/

namespace Gamelib

/-- Candidate placements share a screen. Each occurrence keeps its chosen
rectangle throughout its half-open time window. -/
structure TimedLayout (I T C : Type) where
  safe : Rect
  options : Booking I T → List C
  frame : Booking I T → C → Rect

namespace TimedLayout
variable {I T C : Type} (layout : TimedLayout I T C)

/-- First shared tick and top-left shared pixel, if both exist. -/
def collision? (a b : Booking I T × C) : Option (Nat × Point2) :=
  let x := layout.frame a.1 a.2
  let y := layout.frame b.1 b.2
  if a.1.slot.overlap b.1.slot && x.overlaps y then
    some (max a.1.slot.start b.1.slot.start,(x.intersection y).origin)
  else none

def Shared (a b : Booking I T × C) (t : Nat) (p : Point2) :=
  a.1.slot.active t ∧ b.1.slot.active t ∧
    (layout.frame a.1 a.2).contains p ∧ (layout.frame b.1 b.2).contains p

theorem collision?_spec (a b : Booking I T × C) :
    match layout.collision? a b with
    | none => ∀ t p, ¬layout.Shared a b t p
    | some (t,p) => layout.Shared a b t p ∧
      ∀ u q, layout.Shared a b u q → t ≤ u ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  simp only [collision?]
  have ord := a.1.slot.ordered
  have ord' := b.1.slot.ordered
  by_cases hit : (a.1.slot.overlap b.1.slot &&
      (layout.frame a.1 a.2).overlaps (layout.frame b.1 b.2)) = true
  · rw [ite_eq_left hit]
    obtain ⟨time,frames⟩ := Bool.and_eq_true_iff.mp hit
    have inside := Rect.intersection_origin frames
    simp only [Window.overlap,Bool.and_eq_true,decide_eq_true_eq] at time
    refine ⟨⟨?_,?_,inside⟩,fun u q ⟨ha,hb,pa,pb⟩ => ⟨?_,Rect.intersection_origin_le pa pb⟩⟩
    all_goals simp [Window.active] at *; omega
  · rw [ite_eq_right hit]
    rintro t p ⟨ha,hb,pa,pb⟩
    simp only [Bool.and_eq_true] at hit
    exact hit ⟨(Window.shared ..).mpr ⟨t,ha,hb⟩,Rect.shared pa pb⟩

/-- The two placements share no pixel while both bookings are active. -/
def clear (a b : Booking I T × C) := (layout.collision? a b).isNone

theorem clear_iff (a b : Booking I T × C) :
    layout.clear a b ↔ ∀ t p, ¬layout.Shared a b t p := by
  have spec := layout.collision?_spec a b
  unfold clear
  cases h : layout.collision? a b with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some hit =>
    obtain ⟨t,p⟩ := hit
    rw [h] at spec
    exact iff_of_false (by simp) (fun no => no t p spec.1)

/-- The frame has positive area and stays inside the safe rectangle throughout
the booking. This check does not require a listed option. -/
def fits (e : Booking I T × C) := layout.safe.fits (layout.frame e.1 e.2)

theorem fits_iff (a : Booking I T × C) :
    layout.fits a ↔ ∀ t, a.1.slot.active t → layout.safe.fits (layout.frame a.1 a.2) := by
  refine ⟨fun h _ _ => h,fun h => h a.1.slot.start ?_⟩
  simp [Window.active,a.1.slot.ordered]

end TimedLayout

end Gamelib
