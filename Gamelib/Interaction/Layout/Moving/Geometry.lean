import Gamelib.Space.PixelPath
import Gamelib.Time.Settings.Windows
import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Spacetime.Basic

/-! Check frame bounds and collisions for moving notices. -/

namespace Gamelib

/-- Each candidate follows a path in absolute ticks. The frame function maps
the current anchor to the rectangle occupied by the notice. -/
structure MovingLayout (I T C : Type) where
  safe : Rect
  options : Booking I T → List C
  path : Booking I T → C → PixelPath
  frame : Booking I T → C → Point2 → Rect

namespace MovingLayout
variable {I T C : Type} (layout : MovingLayout I T C)

def frameAt (a : Booking I T × C) (t : Nat) :=
  layout.frame a.1 a.2 ((layout.path a.1 a.2).position t)

/-- Active intervals with a zero-area frame or a frame outside the safe area. -/
def unsafeRuns (a : Booking I T × C) :=
  let path := layout.path a.1 a.2
  let render := layout.frame a.1 a.2
  Timed.matchRuns (render path.first.event) (path.changes render) () []
    (fun r _ => !layout.safe.fits r) a.1.slot

theorem unsafeRuns_spec (a : Booking I T × C) :
    let ws := layout.unsafeRuns a
    ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ a.1.slot.active t ∧ ¬layout.safe.fits (layout.frameAt a t) := by
  simp only [unsafeRuns]
  refine ⟨(Timed.matchRuns_spec ..).1,fun t => ?_⟩
  rw [(Timed.matchRuns_spec ..).2]
  simp [PixelPath.replay,frameAt]

/-- Intersect the booking windows before comparing the two paths. -/
def collisionRuns (a b : Booking I T × C) : List Window :=
  let lo := max a.1.slot.start b.1.slot.start
  let hi := min a.1.slot.stop b.1.slot.stop
  if h : lo < hi then
    let x := layout.path a.1 a.2
    let y := layout.path b.1 b.2
    let f := layout.frame a.1 a.2
    let g := layout.frame b.1 b.2
    Timed.matchRuns (f x.first.event) (x.changes f) (g y.first.event) (y.changes g)
      Rect.overlaps ⟨lo,hi,h⟩
  else []

def Shared (a b : Booking I T × C) (t : Nat) (p : Point2) :=
  a.1.slot.active t ∧ b.1.slot.active t ∧
    (layout.frameAt a t).contains p ∧ (layout.frameAt b t).contains p

theorem collisionRuns_spec (a b : Booking I T × C) :
    let ws := layout.collisionRuns a b
    ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ ∃ p, layout.Shared a b t p := by
  simp only [collisionRuns]
  split
  · refine ⟨(Timed.matchRuns_spec ..).1,fun t => ?_⟩
    rw [(Timed.matchRuns_spec ..).2,PixelPath.replay,PixelPath.replay]
    let x := layout.frameAt a t
    let y := layout.frameAt b t
    constructor
    · rintro ⟨on,hit⟩
      change x.overlaps y at hit
      refine ⟨(x.intersection y).origin,?_,?_,Rect.intersection_origin hit⟩
      all_goals simp [Window.active] at on ⊢; omega
    · rintro ⟨p,ha,hb,pa,pb⟩
      exact ⟨by simp [Window.active] at ha hb ⊢; omega,Rect.shared pa pb⟩
  · refine ⟨by simp,fun t => ?_⟩
    simp only [List.not_mem_nil,false_and,exists_false, false_iff]
    rintro ⟨p,ha,hb,_⟩
    simp [Window.active] at ha hb
    omega

private theorem firstRun (ws : List Window) (P : Nat → Prop)
    (spec : ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ P t) :
    match ws.head?.map Window.start with
    | none => ∀ t, ¬ P t
    | some t => P t ∧ ∀ u, P u → t ≤ u := by
  obtain ⟨order,iff⟩ := spec
  cases ws with
  | nil => simp [← iff]
  | cons s rest =>
    have ord := s.ordered
    refine ⟨(iff _).mp ⟨s,by simp,by simp [Window.active,ord]⟩,fun u h => ?_⟩
    obtain ⟨v,m,on⟩ := (iff u).mpr h
    simp [Window.active] at on
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := (List.pairwise_cons.mp order).1 v m
      omega

/-- First active tick when the frame fails the safe-area check. -/
def firstUnsafe? (a : Booking I T × C) : Option Nat :=
  (layout.unsafeRuns a).head?.map Window.start

theorem firstUnsafe?_spec (a : Booking I T × C) :
    let bad := fun t => a.1.slot.active t ∧ ¬layout.safe.fits (layout.frameAt a t)
    match layout.firstUnsafe? a with
    | none => ∀ t, ¬ bad t
    | some t => bad t ∧ ∀ u, bad u → t ≤ u :=
  firstRun _ _ (layout.unsafeRuns_spec a)

/-- Top-left shared pixel at the earliest active collision tick. -/
def collision? (a b : Booking I T × C) : Option (Nat × Point2) :=
  ((layout.collisionRuns a b).head?.map Window.start).map fun t =>
    let x := layout.frameAt a t
    let y := layout.frameAt b t
    (t,(x.intersection y).origin)

theorem collision?_spec (a b : Booking I T × C) :
    match layout.collision? a b with
    | none => ∀ t p, ¬layout.Shared a b t p
    | some (t,p) => layout.Shared a b t p ∧
      (∀ u q, layout.Shared a b u q → t ≤ u) ∧
      ∀ q, layout.Shared a b t q → p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have first := firstRun _ _ (layout.collisionRuns_spec a b)
  unfold collision?
  cases e : (layout.collisionRuns a b).head?.map Window.start with
  | none => simpa [e] using first
  | some t =>
    rw [e] at first
    obtain ⟨⟨p,ha,hb,pa,pb⟩,early⟩ := first
    exact ⟨⟨ha,hb,Rect.intersection_origin (Rect.shared pa pb)⟩,
      fun u q h => early u ⟨q,h⟩,fun _ h => Rect.intersection_origin_le h.2.2.1 h.2.2.2⟩

private theorem empty_iff (ws : List Window) :
    ws.isEmpty ↔ ∀ t, ¬∃ s ∈ ws, s.active t := by
  cases ws with
  | nil => simp
  | cons s rest =>
    exact iff_of_false (by simp) (fun h => h s.start ⟨s,by simp,by simp [Window.active,s.ordered]⟩)

/-- The frame has positive area and stays inside the safe rectangle throughout
the booking. This check does not require a listed option. -/
def fits (a : Booking I T × C) := (layout.unsafeRuns a).isEmpty

/-- The two placements share no pixel while both bookings are active. -/
def clear (a b : Booking I T × C) := (layout.collisionRuns a b).isEmpty

theorem fits_iff (a : Booking I T × C) :
    layout.fits a ↔ ∀ t, a.1.slot.active t → layout.safe.fits (layout.frameAt a t) := by
  rw [fits,empty_iff]
  simp [(layout.unsafeRuns_spec a).2]

theorem clear_iff (a b : Booking I T × C) :
    layout.clear a b ↔ ∀ t p, ¬layout.Shared a b t p := by
  simp only [clear,empty_iff,(layout.collisionRuns_spec a b).2,not_exists]

end MovingLayout

end Gamelib
