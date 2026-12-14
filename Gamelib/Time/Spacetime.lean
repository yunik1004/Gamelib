import Gamelib.Core.Foundation
namespace Gamelib

structure Interval (Time : Type) [LE Time] where
  first : Time
  last : Time
  ordered : first ≤ last

def Interval.contains {T : Type} [LE T] (i : Interval T) (t : T) : Prop :=
  i.first ≤ t ∧ t ≤ i.last

instance {T : Type} [LE T] [DecidableLE T] (i : Interval T) (t : T) :
    Decidable (i.contains t) := by unfold Interval.contains; infer_instance

structure Timed (Time Event : Type) where
  atTime : Time
  event : Event
  deriving Repr

abbrev Timeline (Time Event : Type) := List (Timed Time Event)
abbrev Region (Point : Type) := Point → Prop

structure Transform (Local World : Type) where
  apply : Local → World

def Region.preimage {A B : Type} (r : Region B) (f : Transform A B) : Region A :=
  fun x => r (f.apply x)

end Gamelib
