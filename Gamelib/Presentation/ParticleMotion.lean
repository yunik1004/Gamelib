import Gamelib.Presentation.Animation
import Gamelib.Presentation.Particles.Emitter
import Gamelib.Space.Rigid

/-! Sample a particle by its birth tick and ordinal within that tick's births. -/

namespace Gamelib.Particle

/-- Initial world position, velocity per tick and constant acceleration per tick squared. -/
structure Motion where
  origin : Vector3 := ⟨0,0,0⟩
  velocity : Vector3 := ⟨0,0,0⟩
  acceleration : Vector3 := ⟨0,0,0⟩
  deriving DecidableEq, Repr

private def scaled (v : Vector3) (k : Rat) : Vector3 := ⟨v.x*k,v.y*k,v.z*k⟩

/-- Evaluate the trajectory directly, including at fractional ages. -/
def Motion.position (m : Motion) (age : Rat) : Vector3 :=
  m.origin + scaled m.velocity age + scaled m.acceleration (age * age / 2)

def Motion.velocityAt (m : Motion) (age : Rat) : Vector3 :=
  m.velocity + scaled m.acceleration age

/-- Advancing the starting conditions and then sampling gives the same position. -/
theorem Motion.position_add (m : Motion) (a b : Rat) :
    m.position (a+b) =
      ({m with origin := m.position a, velocity := m.velocityAt a} : Motion).position b := by
  simp only [position,velocityAt,scaled,Vector3.add_eq,Vector3.mk.injEq]
  grind

/-- Linear-light RGB can exceed one for emissive particles. Size and opacity
are scalar keys. Sampling clamps them after interpolation. -/
structure Appearance where
  size : Rat := 1
  color : Vector3 := ⟨1,1,1⟩
  opacity : Rat := 1
  deriving DecidableEq, Repr

def Appearance.mix (a b : Appearance) (w : Rat) : Appearance :=
  ⟨(1-w)*a.size + w*b.size,a.color.lerp b.color w,(1-w)*a.opacity + w*b.opacity⟩

def Appearance.clamp (a : Appearance) : Appearance :=
  {a with size := max 0 a.size, opacity := min 1 (max 0 a.opacity)}

theorem Appearance.clamp_bounds (a : Appearance) :
    0 ≤ a.clamp.size ∧ 0 ≤ a.clamp.opacity ∧ a.clamp.opacity ≤ 1 := by
  simp only [clamp,Rat.min_def,Rat.max_def]
  grind

/-- Motion and visual state at a single tick. -/
structure Sample where
  position : Vector3
  velocity : Vector3
  appearance : Appearance
  deriving DecidableEq, Repr

namespace Emitter

variable {I : Type} (e : Emitter I) (motion : Motion) (curve : Animation.Clip.Index Appearance)
  (birth ordinal tick : Nat)

/-- Use an indexed curve with one tick per tick of particle life. The ordinal
starts at zero for each birth tick. Reject absent births, a mismatched duration
and samples outside the half-open lifetime. The final key holds until expiry. -/
def sample? : Option Sample :=
  let age := tick - birth
  if live : birth ≤ tick ∧ age < curve.duration ∧ curve.duration = e.lifetime ∧
      ordinal < e.births birth then
    some ⟨motion.position age,motion.velocityAt age,
      (curve.sample Appearance.mix ⟨age,live.2.1⟩).clamp⟩
  else none

theorem sample?_isSome_iff :
    (e.sample? motion curve birth ordinal tick).isSome ↔
      curve.duration = e.lifetime ∧ ordinal < e.births birth ∧
        birth ≤ tick ∧ tick < birth + e.lifetime := by
  unfold sample?
  dsimp only
  split <;> simp <;> omega

theorem sample?_bounds {out : Sample}
    (hit : e.sample? motion curve birth ordinal tick = some out) :
    0 ≤ out.appearance.size ∧ 0 ≤ out.appearance.opacity ∧ out.appearance.opacity ≤ 1 := by
  unfold sample? at hit
  dsimp only at hit
  split at hit
  · cases hit
    exact Appearance.clamp_bounds _
  contradiction

end Emitter
end Gamelib.Particle
