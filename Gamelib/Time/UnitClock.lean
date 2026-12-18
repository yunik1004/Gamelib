import Gamelib.Core.Rate
import Gamelib.Presentation.Feedback.Rules
import Gamelib.Time.TickGrid.Basic

/-! Convert tagged frame and tick positions through exact timestamps in seconds. -/

namespace Gamelib

namespace UnitClock
inductive Second
inductive Millisecond
inductive Frame
inductive Tick

abbrev Seconds := Quantity Second Rat
abbrev Milliseconds := Quantity Millisecond Rat

def seconds (ms : Milliseconds) : Seconds := (Rate.mk (1/1000)).apply ms

def milliseconds (s : Seconds) : Milliseconds := (Rate.mk 1000).apply s

@[simp] theorem milliseconds_seconds (ms : Milliseconds) :
    milliseconds (seconds ms) = ms := by
  cases ms
  simp only [milliseconds,seconds,Rate.apply,Quantity.mk.injEq]
  grind

@[simp] theorem seconds_milliseconds (s : Seconds) :
    seconds (milliseconds s) = s := by
  cases s
  simp only [milliseconds,seconds,Rate.apply,Quantity.mk.injEq]
  grind

end UnitClock

/-- A discrete clock with a typed rate per second. Use a separate unit tag
for each timeline whose positions must stay distinct. -/
structure UnitClock (U : Type) where
  rate : Rate U UnitClock.Second
  origin : UnitClock.Seconds := ⟨0⟩
  positive : 0 < rate.value := by decide +kernel

instance {U : Type} : DecidableEq (UnitClock U)
  | ⟨a,b,_⟩, ⟨x,y,_⟩ =>
    decidable_of_iff (a = x ∧ b = y) (by simp)

instance {U : Type} : Repr (UnitClock U) where
  reprPrec v _ := "UnitClock " ++ repr (v.rate,v.origin)

namespace UnitClock
variable {U V D : Type} (source : UnitClock U)

def grid : TickGrid := ⟨source.origin.value,source.rate.value,source.positive⟩

def timeAt (position : Quantity U) : Seconds := ⟨source.grid.timeAt position.value⟩

/-- Reject timestamps before the origin and between samples. -/
def position? (time : Seconds) : Option (Quantity U) :=
  (source.grid.tick? time.value).map Quantity.mk

theorem position?_iff (time : Seconds) (position : Quantity U) :
    source.position? time = some position ↔ source.timeAt position = time := by
  cases position
  cases time
  simp [position?,Option.map_eq_some_iff,TickGrid.tick?_eq_some_iff,timeAt]

/-- Convert positions without rounding. Both clocks can have nonzero origins. -/
def convert? (target : UnitClock V) (position : Quantity U) : Option (Quantity V) :=
  target.position? (source.timeAt position)

theorem convert?_iff (target : UnitClock V) (i : Quantity U) (j : Quantity V) :
    source.convert? target i = some j ↔ source.timeAt i = target.timeAt j := by
  rw [convert?,position?_iff,eq_comm]

theorem convert?_reverse {target : UnitClock V} {i : Quantity U} {j : Quantity V}
    (ok : source.convert? target i = some j) : target.convert? source j = some i :=
  (target.convert?_iff source j i).mpr ((source.convert?_iff target i j).mp ok).symm

/-- Apply speed to a count of elapsed units. The clock origin contributes
no extra travel time. The distance unit follows the speed's numerator. -/
def distance (speed : Rate D Second) (elapsed : Quantity U) : Quantity D Rat :=
  speed.apply ⟨elapsed.value / source.rate.value⟩

/-- Convert a tagged cue position to a tick on the playback clock. Erase
the tick tag only after checking representability. Preserve the occurrence. -/
def cue? {E C I : Type} (playback : UnitClock Tick)
    (entry : Timed (Quantity U) (Cue E C I)) : Option (Timed Nat (Cue E C I)) :=
  (source.convert? playback entry.atTime).map fun tick => ⟨tick.value,entry.event⟩

theorem cue?_iff {E C I : Type} (playback : UnitClock Tick)
    (entry : Timed (Quantity U) (Cue E C I)) (out : Timed Nat (Cue E C I)) :
    source.cue? playback entry = some out ↔
      source.timeAt entry.atTime = playback.timeAt ⟨out.atTime⟩ ∧ entry.event = out.event := by
  cases out
  simp only [cue?,Option.map_eq_some_iff,convert?_iff,Timed.mk.injEq]
  constructor
  · rintro ⟨⟨n⟩,ok,rfl,rfl⟩
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,ok,rfl,rfl⟩

end UnitClock
end Gamelib
