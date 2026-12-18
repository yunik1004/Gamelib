import Gamelib.Physics.BodyDynamics
import Gamelib.Presentation.BlendMachine
import Gamelib.Time.UnitPlayback

/-! Keep distance, mass and elapsed animation time distinct at simulation boundaries. -/

namespace Gamelib
namespace UnitClock
variable {U V : Type} (source : UnitClock U) (target : UnitClock V)

/-- Duration of a sample count in seconds, independent of the clock origin. -/
def elapsed (count : Quantity U) : Seconds := ⟨count.value / source.rate.value⟩

/-- Convert durations, ignoring offsets on both clocks. Reject fractional target counts. -/
def convertSpan? (count : Quantity U) : Option (Quantity V) :=
  ({target with origin := ⟨0⟩} : UnitClock V).position? (source.elapsed count)

theorem convertSpan?_iff (a : Quantity U) (b : Quantity V) :
    source.convertSpan? target a = some b ↔ source.elapsed a = target.elapsed b := by
  rw [convertSpan?,position?_iff]
  simp [timeAt,grid,TickGrid.timeAt,elapsed,Rat.zero_add,eq_comm]

end UnitClock

namespace Motion
namespace UnitBody
inductive Radian
inductive InverseMass (M : Type)
inductive InverseInertia (D M : Type)
inductive Impulse (D M : Type)
inductive Force (D M : Type)
end UnitBody

/-- A rigid body in project distance and mass units, with velocities per second.
Spin uses radians per second. An inverse mass or inertia of zero locks that motion. -/
structure UnitBody (D M : Type) where
  position : Quantity D Vector3 := ⟨⟨0,0,0⟩⟩
  rotation : Rotation3 := .identity
  velocity : Velocity3 D UnitClock.Second := ⟨⟨0⟩,⟨0⟩,⟨0⟩⟩
  spin : Velocity3 UnitBody.Radian UnitClock.Second := ⟨⟨0⟩,⟨0⟩,⟨0⟩⟩
  inverseMass : Quantity (UnitBody.InverseMass M) Rat := ⟨1⟩
  inverseInertia : Quantity (UnitBody.InverseInertia D M) Rat := ⟨1⟩
  valid : 0 ≤ inverseMass.value ∧ 0 ≤ inverseInertia.value := by decide +kernel

namespace UnitBody
variable {D M : Type}

/-- Strip unit tags at the integration boundary. -/
def toBody (b : UnitBody D M) : DynamicBody :=
  ⟨⟨b.position.value,b.rotation⟩,⟨b.velocity.x.value,b.velocity.y.value,b.velocity.z.value⟩,
    ⟨b.spin.x.value,b.spin.y.value,b.spin.z.value⟩,b.inverseMass.value,b.inverseInertia.value,b.valid⟩

/-- Assign the caller's distance and mass conventions to an existing body.
The supplied data must already use seconds. -/
def ofBody (b : DynamicBody) : UnitBody D M :=
  ⟨⟨b.pose.position⟩,b.pose.rotation,⟨⟨b.velocity.x⟩,⟨b.velocity.y⟩,⟨b.velocity.z⟩⟩,
    ⟨⟨b.spin.x⟩,⟨b.spin.y⟩,⟨b.spin.z⟩⟩,⟨b.inverseMass⟩,⟨b.inverseInertia⟩,b.valid⟩

@[simp] theorem ofBody_toBody (b : UnitBody D M) : ofBody b.toBody = b := rfl

@[simp] theorem toBody_ofBody (D M : Type) (b : DynamicBody) :
    (ofBody (D := D) (M := M) b).toBody = b := rfl

/-- Apply an instantaneous impulse in mass times distance per second. -/
def impulse (b : UnitBody D M) (atPoint : Quantity D Vector3)
    (j : Quantity (Impulse D M) Vector3) : UnitBody D M :=
  ofBody (b.toBody.impulse atPoint.value j.value)

theorem impulse_center (b : UnitBody D M) (j : Quantity (Impulse D M) Vector3) :
    (b.impulse b.position j).spin = b.spin := by
  simp only [impulse,ofBody,show b.position.value = b.toBody.pose.position from rfl,
    DynamicBody.impulse_center]
  rfl

/-- Apply constant force in mass times distance per second squared for one
semi-implicit step. Nonpositive elapsed time leaves the body unchanged. -/
def advance (b : UnitBody D M) (elapsed : UnitClock.Seconds)
    (force : Quantity (Force D M) Vector3) (atPoint : Quantity D Vector3) : UnitBody D M :=
  ofBody (b.toBody.advance elapsed.value force.value atPoint.value)

/-- Take one step over a whole span. Splitting the span into smaller
integration steps can change the resulting pose. -/
def advanceSamples {U : Type} (b : UnitBody D M) (clock : UnitClock U) (span : Quantity U)
    (force : Quantity (Force D M) Vector3) (atPoint : Quantity D Vector3) :=
  b.advance (clock.elapsed span) force atPoint

theorem advanceSamples_convert {U V : Type} (b : UnitBody D M)
    {source : UnitClock U} {target : UnitClock V} {a : Quantity U} {c : Quantity V}
    (ok : source.convertSpan? target a = some c) (force : Quantity (Force D M) Vector3)
    (atPoint : Quantity D Vector3) :
    b.advanceSamples source a force atPoint = b.advanceSamples target c force atPoint := by
  rw [advanceSamples,advanceSamples,(source.convertSpan?_iff target a c).mp ok]

end UnitBody
end Motion

namespace Animation
open UnitClock

/-- Require both the earliest trigger age and the blend duration to land on
whole playback ticks. Frame zero is the local clip start. -/
def Transition.fromFrames? {S I : Type} (film : UnitClock Frame) (playback : UnitClock Tick)
    (target : S) (accepts : I → Bool) (minimumAge duration : Quantity Frame) :
    Option (Transition S I) := do
  let first ← film.convertSpan? playback minimumAge
  let span ← film.convertSpan? playback duration
  return ⟨target,accepts,first.value,span.value⟩

namespace BlendMachine.Cursor
variable {S : Type} (c : Cursor S)

def ageTicks : Quantity Tick := ⟨c.age⟩

/-- Advance both local clocks only if the full span converts exactly. -/
def advanceFrames? (film : UnitClock Frame) (playback : UnitClock Tick) (frames : Quantity Frame) :=
  (film.convertSpan? playback frames).map fun ticks => c.advance ticks.value

theorem advanceFrames?_age {film : UnitClock Frame} {playback : UnitClock Tick}
    {frames : Quantity Frame} {out : Cursor S} (ok : c.advanceFrames? film playback frames = some out) :
    ∃ ticks, playback.elapsed ticks = film.elapsed frames ∧ out.ageTicks = c.ageTicks + ticks := by
  obtain ⟨ticks,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨ticks,((film.convertSpan?_iff playback frames ticks).mp hit).symm,rfl⟩

end BlendMachine.Cursor
end Animation
end Gamelib
