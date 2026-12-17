import Gamelib.Time.VoiceStealing.Playback
import Gamelib.Time.Voices.Scheduling

/-! Select a fixed priority or sequential admission policy at a given capacity. -/

namespace Gamelib.VoicePool

/-- Choose the admission rule independently of the capacity under test. -/
inductive Allocation (T : Type) where
  | priority (rank : T → Nat)
  | stealing (score : Voice T → Voice T → Option Nat)

namespace Allocation
variable {I T : Type} (rule : Allocation T) [DecidableEq I] (bus : I)
  (bookings : List (Booking I T))

def frames (schedule : Prepared T) (capacity : Nat) :=
  match rule with
  | .priority rank => schedule.frames ⟨capacity,rank⟩
  | .stealing score => (Stealing.mk capacity score).frames schedule

theorem follows_frames (capacity : Nat) :
    Follows (requests bus bookings) [] (times (requests bus bookings))
      (rule.frames (prepare bus bookings) capacity) := by
  cases rule with
  | priority rank => exact (VoicePool.mk capacity rank).follows_frames bus bookings
  | stealing score => exact (Stealing.mk capacity score).follows_frames bus bookings

/-- Either policy fills every available channel before losing a voice. -/
theorem frame_capacity (capacity : Nat) {f : Frame T}
    (mem : f ∈ rule.frames (prepare bus bookings) capacity) :
    f.playing.length ≤ capacity ∧ (f.lost ≠ [] → f.playing.length = capacity) := by
  cases rule with
  | priority rank =>
    have valid := (VoicePool.mk capacity rank).frames_valid bus bookings f mem
    exact ⟨valid.1,valid.2.1⟩
  | stealing score =>
    let policy := Stealing.mk capacity score
    exact ⟨policy.frames_bound _ _ mem,policy.full_of_loss _ mem⟩

end Allocation
end Gamelib.VoicePool
