import Gamelib.Presentation.Representation
namespace Gamelib

/-- Define a sequence by segment durations and the final value. -/
structure Sequence (Time Value : Type) where
  segments : List (Value × Time)
  last : Value
  deriving Repr

variable {T V W : Type}

def Sequence.fromTime [Add T] (seq : Sequence T V) (start : T) : Timeline T V :=
  let rec emit (t : T) : List (V × T) → Timeline T V
    | [] => [⟨t,seq.last⟩]
    | (v,d) :: tail => ⟨t,v⟩ :: emit (t+d) tail
  emit start seq.segments

def Sequence.animation [Add T] [OfNat T 0] (seq : Sequence T V) : Animation T V :=
  ⟨seq.fromTime 0⟩

def Timeline.shift [Add T] (offset : T) (xs : Timeline T V) : Timeline T V :=
  xs.map fun x => ⟨offset+x.atTime,x.event⟩

/-- Expand relative cue times. Ties preserve input order. -/
def Timeline.expand [Add T] [LE T] [DecidableLE T] (xs : Timeline T V)
    (effects : V → Timeline T W) : Timeline T W :=
  (xs.flatMap fun x => shift x.atTime (effects x.event)).mergeSort
    (fun a b => a.atTime ≤ b.atTime)

def Timeline.ordered [LE T] (xs : Timeline T V) : Prop :=
  xs.Pairwise fun a b => a.atTime ≤ b.atTime

end Gamelib
