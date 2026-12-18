import Gamelib.Time.UnitClock
import Gamelib.Time.TickGrid
import Gamelib.Space.Rotation

/-! Convert whole playback timelines and apply typed three-axis velocities. -/

namespace Gamelib

namespace UnitClock
variable {U V A : Type} (source : UnitClock U) (target : UnitClock V)

/-- Resolve absolute seconds without sorting or combining simultaneous events. -/
def timestamps (events : Timeline (Quantity U) A) : Timeline Rat A :=
  events.map fun e => ⟨(source.timeAt e.atTime).value,e.event⟩

/-- Change clocks without rounding. Reject the whole timeline if any position
is unrepresentable. Use `playback?` to enforce order and an end position. -/
def timeline? (events : Timeline (Quantity U) A) : Option (Timeline (Quantity V) A) :=
  events.mapM fun e => (source.convert? target e.atTime).map fun t => ⟨t,e.event⟩

theorem timeline?_iff (events : Timeline (Quantity U) A) (out : Timeline (Quantity V) A) :
    source.timeline? target events = some out ↔
      source.timestamps events = target.timestamps out := by
  unfold timeline? timestamps
  induction events generalizing out with
  | nil => cases out <;> simp
  | cons x xs ih =>
    cases out with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons y ys =>
      cases x
      cases y
      simp [List.mapM_cons,Option.bind_eq_some_iff,Option.map_eq_some_iff,
        convert?_iff,ih,timeAt]
      grind

/-- The first off-grid event. The index starts at zero. A negative target
position precedes the target origin. Otherwise the position is fractional. -/
structure TimingIssue (From To : Type) where
  index : Nat
  position : Quantity From
  targetPosition : Quantity To Rat

instance {U V : Type} : DecidableEq (TimingIssue U V)
  | ⟨a,b,c⟩, ⟨x,y,z⟩ =>
    decidable_of_iff (a = x ∧ b = y ∧ c = z) (by simp)

instance {U V : Type} : Repr (TimingIssue U V) where
  reprPrec v _ := "TimingIssue " ++ repr (v.index,v.position,v.targetPosition)

private def scanTimes : Nat → Timeline (Quantity U) A → Option (TimingIssue U V)
  | _, [] => none
  | i, e::es =>
    if (source.convert? target e.atTime).isSome then scanTimes (i+1) es
    else
      let t := source.timeAt e.atTime
      some ⟨i,e.atTime,⟨(t.value-target.origin.value)*target.rate.value⟩⟩

/-- Diagnose exact conversion before applying any sorting or stop-time policy. -/
def timelineIssue? (events : Timeline (Quantity U) A) := source.scanTimes target 0 events

theorem timelineIssue?_none (events : Timeline (Quantity U) A) :
    source.timelineIssue? target events = none ↔ (source.timeline? target events).isSome := by
  unfold timelineIssue? timeline?
  generalize 0 = i
  induction events generalizing i with
  | nil => simp [scanTimes]
  | cons e es ih =>
    rw [scanTimes,List.mapM_cons]
    cases h : source.convert? target e.atTime with
    | none => simp
    | some tick =>
      simp only [Option.isSome_some,↓reduceIte,ih]
      cases es.mapM (fun e => (source.convert? target e.atTime).map fun t => ⟨t,e.event⟩ :
        Timed (Quantity U) A → Option (Timed (Quantity V) A)) <;> simp

/-- Produce a native timeline for the target clock. The target origin and
the converted stop are inclusive. Equal ticks preserve input order. -/
def playback? (stop : Quantity U) (events : Timeline (Quantity U) A) :=
  target.grid.frame? (source.timeAt stop).value (source.timestamps events)

theorem playback?_iff (stop : Quantity U) (events : Timeline (Quantity U) A)
    (duration : Nat) (ticks : Timeline Nat A) :
    source.playback? target stop events = some (duration,ticks) ↔
      target.timeAt ⟨duration⟩ = source.timeAt stop ∧
      target.grid.times ticks = source.timestamps events ∧
      ticks.Pairwise (fun x y => x.atTime ≤ y.atTime) ∧
      ∀ x ∈ ticks, x.atTime ≤ duration := by
  simp only [playback?,TickGrid.frame?_eq_some_iff,timeAt,Quantity.mk.injEq]

end UnitClock

/-- Signed velocity with the same distance and time units on all three axes. -/
structure Velocity3 (D T : Type) where
  x : Rate D T
  y : Rate D T
  z : Rate D T

instance {D T : Type} : DecidableEq (Velocity3 D T)
  | ⟨a,b,c⟩, ⟨x,y,z⟩ =>
    decidable_of_iff (a = x ∧ b = y ∧ c = z) (by simp)

instance {D T : Type} : Repr (Velocity3 D T) where
  reprPrec v _ := "Velocity3 " ++ repr (v.x,v.y,v.z)

namespace Velocity3
variable {D T U : Type}

def displacement (v : Velocity3 D T) (elapsed : Quantity T Rat) : Quantity D Vector3 :=
  ⟨⟨(v.x.apply elapsed).value,(v.y.apply elapsed).value,(v.z.apply elapsed).value⟩⟩

/-- Express velocity per sample. Only elapsed time affects displacement. -/
def perSample (v : Velocity3 D UnitClock.Second) (clock : UnitClock U) : Velocity3 D U :=
  let period : Rate UnitClock.Second U := ⟨clock.rate.value⁻¹⟩
  ⟨v.x.compose period,v.y.compose period,v.z.compose period⟩

theorem perSample_displacement (v : Velocity3 D UnitClock.Second) (clock : UnitClock U)
    (elapsed : Quantity U Rat) :
    (v.perSample clock).displacement elapsed =
      v.displacement ⟨elapsed.value / clock.rate.value⟩ := by
  simp only [perSample,displacement,Rate.compose,Rate.apply,Rat.div_def,Quantity.mk.injEq,
    Vector3.mk.injEq]
  grind

end Velocity3
end Gamelib
