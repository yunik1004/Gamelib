import Gamelib.Core.Foundation
namespace Gamelib

structure Timed (Time Event : Type) where
  atTime : Time
  event : Event
  deriving Repr, DecidableEq

abbrev Timeline (Time Event : Type) := List (Timed Time Event)
abbrev Region (Point : Type) := Point → Prop

structure Transform (Local World : Type) where
  apply : Local → World

def Region.preimage {A B : Type} (r : Region B) (f : Transform A B) : Region A :=
  fun x => r (f.apply x)

end Gamelib
