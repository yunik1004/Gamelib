import Gamelib.Presentation.Representation.Basic

namespace Gamelib

/-- Define a sequence by segment durations and the final value. -/
structure Sequence (Time Value : Type) where
  segments : List (Value × Time)
  last : Value
  deriving Repr

variable {T V W : Type}

/-- Emit each segment at its start, followed by the final value. Zero durations
preserve ties in segment order. Compiled playback uses constant call stack. -/
def Sequence.fromTime [Add T] (seq : Sequence T V) (start : T) : Timeline T V :=
  let rec emit (t : T) : List (V × T) → Timeline T V
    | [] => [⟨t,seq.last⟩]
    | (v,d) :: tail => ⟨t,v⟩ :: emit (t+d) tail
  emit start seq.segments

private def emitRev [Add T] (last : V) (t : T) (rev : Timeline T V) :
    List (V × T) → Timeline T V
  | [] => (⟨t,last⟩ :: rev).reverse
  | (v,d) :: rest => emitRev last (t+d) (⟨t,v⟩ :: rev) rest

private theorem emitRev_eq [Add T] (seq : Sequence T V) (t : T)
    (rev : Timeline T V) (segments : List (V × T)) :
    emitRev seq.last t rev segments = rev.reverse ++ Sequence.fromTime.emit seq t segments := by
  induction segments generalizing t rev with
  | nil => simp [emitRev, Sequence.fromTime.emit]
  | cons pair rest ih =>
    cases pair
    simp [emitRev, Sequence.fromTime.emit, ih]

private def fromTimeTR [Add T] (seq : Sequence T V) (start : T) : Timeline T V :=
  emitRev seq.last start [] seq.segments

@[csimp] private theorem fromTime_eq : @Sequence.fromTime = @fromTimeTR := by
  funext T V inst seq start
  exact (emitRev_eq seq start [] seq.segments).symm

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
