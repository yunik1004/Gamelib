import Gamelib.Time.Spacetime
namespace Gamelib

/-- Half-open windows allow adjacent appointments to share a boundary. -/
structure Window where
  start : Nat
  stop : Nat
  ordered : start < stop := by decide
  deriving Repr

def Window.active (w : Window) (t : Nat) : Bool := w.start ≤ t && t < w.stop
def Window.overlap (w v : Window) : Bool := w.start < v.stop && v.start < w.stop

theorem Window.shared (a b : Window) :
    a.overlap b ↔ ∃ t, a.active t ∧ b.active t := by
  have := a.ordered
  have hb := b.ordered
  simp [active,overlap]
  constructor
  · intro h; exact ⟨max a.start b.start, by omega⟩
  · rintro ⟨t,h⟩; omega

structure Cycle where
  first : Nat
  period : Nat
  positive : period > 0 := by decide

def Cycle.due (c : Cycle) (index : Nat) := c.first + index * c.period
def Cycle.count (c : Cycle) (time : Nat) :=
  if time < c.first then 0 else (time - c.first) / c.period + 1

theorem Cycle.later (c : Cycle) (n : Nat) : c.due n < c.due (n+1) := by
  have := c.positive
  simp [due,Nat.succ_mul]
  omega

structure Booking (Owner Task : Type) where
  owner : Owner
  task : Task
  slot : Window

def conflictsWith {I T : Type} [DecidableEq I] (a b : Booking I T) :=
  a.owner == b.owner && a.slot.overlap b.slot

/-- Inputs carry the minimum over the entire interval, including intermediate dips. -/
def continuousHold (threshold prior minimum elapsed : Nat) :=
  if minimum < threshold then 0 else prior + elapsed

def prioritize {E : Type} (priority : E → Nat) (events : Timeline Nat E) :=
  events.mergeSort fun a b => if a.atTime == b.atTime then priority a.event ≤ priority b.event
    else a.atTime < b.atTime

end Gamelib
