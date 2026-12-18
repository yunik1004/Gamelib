import Gamelib.Presentation.SpatialAudio.Acoustics

/-! Follow a sound path across rooms and compute a direct Doppler shift. -/

namespace Gamelib.RoomAudio

/-- A segment ends at a bounce, doorway or listener. The room supplies travel
speed and band-specific barriers for this leg. Set retention to one for a
lossless crossing and for the listener. -/
structure Leg (B : Type) where
  room : Acoustics B
  destination : Vector3
  retention : Rat := 1
  valid : 0 ≤ retention ∧ retention ≤ 1 := by decide +kernel

/-- Compose elapsed times and linear gains. No stage can amplify the input. -/
def chain (a b : SoundTap) : SoundTap :=
  ⟨a.delay+b.delay,a.gain*b.gain,Rat.mul_nonneg a.valid.1 b.valid.1,by
    have h := Rat.mul_le_mul_of_nonneg_left b.valid.2 a.valid.1
    rw [Rat.mul_one] at h
    exact Rat.le_trans h a.valid.2⟩

variable {B : Type} (band : B)

/-- Advance a running position and cumulative tap by one segment. -/
def advance (state : Vector3 × SoundTap) (leg : Leg B) : Vector3 × SoundTap :=
  let sound := leg.room.direct band state.1 leg.destination
  (leg.destination,chain (chain state.2 sound) ⟨0,leg.retention,leg.valid⟩)

/-- Traverse the supplied segments in order. Round travel up and apply
distance gain separately per leg. Each closed endpoint can touch a barrier
in both rooms. An empty path retains full gain at the source. -/
def path (source : Vector3) (legs : List (Leg B)) : Vector3 × SoundTap :=
  legs.foldl (advance band) (source,⟨0,1,by decide⟩)

theorem path_append (source : Vector3) (first rest : List (Leg B)) :
    path band source (first ++ rest) = rest.foldl (advance band) (path band source first) := by
  simp [path,List.foldl_append]

theorem path_extend (source : Vector3) (legs : List (Leg B)) (leg : Leg B) :
    let before := (path band source legs).2
    let after := (path band source (legs ++ [leg])).2
    before.delay ≤ after.delay ∧ after.gain ≤ before.gain := by
  have le (a b : SoundTap) : (chain a b).gain ≤ a.gain := by
    simpa only [chain,Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left b.valid.2 a.valid.1
  rw [path_append,List.foldl_cons,List.foldl_nil]
  exact ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),Rat.le_trans (le _ _) (le _ _)⟩

/-- Direct frequency multiplier in a stationary medium. Positive radial
speeds mean motion toward the other endpoint. Reject sonic or supersonic
motion in either direction. -/
def doppler? (travel : SoundTravel) (source listener : Rat) : Option Rat :=
  let c := travel.speed
  if -c < source ∧ source < c ∧ -c < listener ∧ listener < c then
    some ((c+listener)/(c-source))
  else none

theorem doppler_rises {travel : SoundTravel} {source listener factor : Rat}
    (ok : doppler? travel source listener = some factor) :
    0 < factor ∧ (1 < factor ↔ 0 < source + listener) := by
  simp only [doppler?] at ok
  split at ok
  · cases ok
    have pos : 0 < travel.speed-source := by grind
    rw [Rat.lt_div_iff pos,Rat.lt_div_iff pos]
    grind
  · contradiction

end Gamelib.RoomAudio
