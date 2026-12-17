import Gamelib.Presentation.SpatialAudio.Barrier
import Gamelib.Presentation.SpatialAudio.Gain
import Gamelib.Presentation.SpatialAudio.Travel

/-! Compute direct sound, single reflections and finite reverb tails by frequency band. -/

namespace Gamelib

/-- Delay from emission in ticks and a linear gain multiplier for one sound path. -/
structure SoundTap where
  delay : Nat
  gain : Rat
  valid : 0 ≤ gain ∧ gain ≤ 1 := by decide +kernel
  deriving Repr, DecidableEq

private theorem retained {x y : Rat} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x * y ∧ x * y ≤ 1 := by
  refine ⟨Rat.mul_nonneg hx.1 hy.1, Rat.le_trans ?_ hx.2⟩
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hy.2 hx.1

namespace SoundTap

private theorem feedback_bounds {f : Rat} (h : 0 ≤ f ∧ f < 1) (n : Nat) :
    0 ≤ f^n ∧ f^n ≤ 1 := by
  induction n with
  | zero => simp; decide
  | succ n ih => rw [Rat.pow_succ]; exact retained ih ⟨h.1,Rat.le_of_lt h.2⟩

/-- Return only the delayed repeats. Each repeat retains a fraction of the previous gain.
Require positive spacing and feedback in [0,1), even for an empty tail. -/
def reverb (tap : SoundTap) (spacing : Nat) (feedback : Rat) (count : Nat) :
    Option (List SoundTap) :=
  if h : 0 < spacing ∧ 0 ≤ feedback ∧ feedback < 1 then
    some ((List.range count).map fun i =>
      ⟨tap.delay + (i+1)*spacing, tap.gain * feedback^(i+1),
        retained tap.valid (feedback_bounds h.2 _)⟩)
  else none

theorem reverb_iff (tap : SoundTap) (spacing : Nat) (feedback : Rat) (count : Nat) :
    (tap.reverb spacing feedback count).isSome ↔
      0 < spacing ∧ 0 ≤ feedback ∧ feedback < 1 := by
  unfold reverb
  split <;> simp_all

/-- The first repeat arrives one spacing after the original. -/
theorem reverb_spec {tap : SoundTap} {spacing count : Nat} {feedback : Rat}
    {tail : List SoundTap} (ok : tap.reverb spacing feedback count = some tail) :
    tail.length = count ∧ ∀ i (h : i < tail.length),
      tail[i].delay = tap.delay + (i+1)*spacing ∧ tail[i].gain = tap.gain * feedback^(i+1) := by
  unfold reverb at ok
  split at ok
  · cases ok
    simp
  · contradiction

end SoundTap

/-- Choose a barrier list per frequency band. Use the same box with different
transmissions to model a wall that passes bass and muffles treble. -/
structure Acoustics (B : Type) where
  curve : DistanceGain
  travel : SoundTravel
  barriers : B → List AudioBarrier

namespace Acoustics
variable {B : Type} (room : Acoustics B) (band : B)

/-- Apply distance gain and every intersected barrier on the segment.
Measure delay at the listening point, independent of ear spacing. -/
def direct (source listener : Vector3) : SoundTap :=
  ⟨room.travel.delay (source-listener),
    room.curve.between source listener *
      AudioBarrier.transmissionGain (room.barriers band) source listener,
    retained (room.curve.bounds _) (AudioBarrier.transmission_bounds _ _ _)⟩

theorem direct_le (source listener : Vector3) :
    (room.direct band source listener).gain ≤ room.curve.between source listener := by
  have h := (AudioBarrier.transmission_bounds (room.barriers band) source listener).2
  simpa only [Rat.mul_one,DistanceGain.between,direct] using
    Rat.mul_le_mul_of_nonneg_left h (room.curve.bounds (source-listener).normSq).1

/-- Use a caller-supplied bounce point. Round travel up to whole ticks and apply
distance and barrier losses on each leg. A shared barrier can attenuate both legs.
Reject reflection gains outside [0,1]. -/
def reflected (source bounce listener : Vector3) (retention : Rat) : Option SoundTap :=
  if ok : 0 ≤ retention ∧ retention ≤ 1 then
    let a := room.direct band source bounce
    let b := room.direct band bounce listener
    some ⟨a.delay + b.delay, a.gain * b.gain * retention, retained (retained a.valid b.valid) ok⟩
  else none

theorem reflected_iff (source bounce listener : Vector3) (retention : Rat) :
    (room.reflected band source bounce listener retention).isSome ↔
      0 ≤ retention ∧ retention ≤ 1 := by
  unfold reflected
  split <;> simp_all

theorem reflected_le {source bounce listener : Vector3} {retention : Rat} {tap : SoundTap}
    (ok : room.reflected band source bounce listener retention = some tap) :
    tap.gain ≤ (room.direct band source bounce).gain ∧
    tap.gain ≤ (room.direct band bounce listener).gain := by
  unfold reflected at ok
  split at ok
  · rename_i h
    cases ok
    let a := room.direct band source bounce
    let b := room.direct band bounce listener
    have le := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.mul_nonneg a.valid.1 b.valid.1)
    rw [Rat.mul_one] at le
    exact ⟨Rat.le_trans le (by simpa only [Rat.mul_one] using
      Rat.mul_le_mul_of_nonneg_left b.valid.2 a.valid.1),
      Rat.le_trans le (by simpa only [Rat.one_mul] using
        Rat.mul_le_mul_of_nonneg_right a.valid.2 b.valid.1)⟩
  · contradiction

end Acoustics
end Gamelib
