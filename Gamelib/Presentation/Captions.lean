import Gamelib.Presentation.Captions.Intervals
import Gamelib.Presentation.Captions.Playback
import Gamelib.Time.Runs.Index

/-! Connect missing display intervals to actual playback, including interruptions. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type}
variable (rows : List (Caption C))
variable [DecidableEq I] (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
    (required : Voice T → Bool) (lead linger : Nat)

/-- Missing ticks for a pool follow actual playback, including interruptions. -/
theorem missing_playing_iff (i : Nat) (review : Window) (t : Nat) :
    (∃ w ∈ (timingRuns rows (pool.durations bus bookings) (·.slot.start)
      required lead linger i review).missing, w.active t) ↔
    review.active t ∧ (∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      v ∈ pool.playingAt bus bookings t) ∧
      ¬∃ c ∈ rows, c.booking = i ∧ c.slot.active t := by
  rw [missing_iff,← pool.durations_order bus bookings]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨v,n,m,idx,req,h⟩
    exact ⟨v,List.mem_map_of_mem m,idx,req,(pool.duration_iff bus bookings m t).mpr h⟩
  · rintro ⟨v,mem,idx,req,h⟩
    obtain ⟨⟨u,n⟩,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨u,n,m,idx,req,(pool.duration_iff bus bookings m t).mp h⟩

end Gamelib.Caption
