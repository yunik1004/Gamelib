namespace Gamelib

structure Timed (Time Event : Type) where
  atTime : Time
  event : Event
  deriving Repr, DecidableEq

abbrev Timeline (Time Event : Type) := List (Timed Time Event)

namespace Timed
variable {E : Type}

def noLater (x y : Timed Nat E) := decide (x.atTime ≤ y.atTime)

end Timed
end Gamelib
