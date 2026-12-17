import Gamelib.Time.Schedule.Window

/-! Assign tasks to owners and select active tasks in booking order. -/

namespace Gamelib

structure Booking (Owner Task : Type) where
  owner : Owner
  task : Task
  slot : Window

namespace Capacity
variable {T I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Active tasks for one owner, in booking order with duplicates.
Include the start tick and exclude the stop tick. -/
def activeAt (t : Nat) :=
  (bookings.filter fun b => b.owner == owner && b.slot.active t).map Booking.task

theorem activeAt_sublist {xs ys : List (Booking I T)} (sub : xs.Sublist ys) (t : Nat) :
    (activeAt owner xs t).Sublist (activeAt owner ys t) :=
  (sub.filter _).map _

end Capacity

/-- Two bookings fit one channel when their half-open windows do not overlap. -/
def Booking.Compatible {I T : Type} (a b : Booking I T) : Prop := a.slot.overlap b.slot = false

def conflictsWith {I T : Type} [DecidableEq I] (a b : Booking I T) :=
  a.owner == b.owner && a.slot.overlap b.slot

end Gamelib
