import Gamelib.Time.Schedule.Booking

/-! Count requests and active bookings by key. -/

namespace Gamelib

/-- The key identifies effects that share an admission rule. -/
structure TimedEffect (K A : Type) where
  key : K
  slot : Window
  payload : A
  deriving Repr

namespace TimedEffect

inductive Rule where
  | stack
  | replace
  | limit (count : Nat)
  deriving Repr, DecidableEq

variable {K A : Type} [DecidableEq K]

/-- Each booking records the effective lifetime and the original request. -/
abbrev Plan (K A : Type) := List (Booking Unit (TimedEffect K A))

def active (plan : Plan K A) (t : Nat) := Capacity.activeAt () plan t

def count (plan : Plan K A) (k : K) (t : Nat) :=
  ((active plan t).filter (·.key == k)).length

/-- Count all requests covering a tick before any admission decisions. -/
def demand (requests : List (TimedEffect K A)) (key : K) (t : Nat) :=
  requests.countP fun e => e.key == key && e.slot.active t

end TimedEffect
end Gamelib
