import Gamelib.Time.TrackBookings
import Gamelib.Time.TrackPeak.Search

namespace Gamelib.Cadence
namespace Mix
variable {K I : Type}
section Bus
variable [DecidableEq K] [DecidableEq I] (keys : List K) (cycle : K → Cycle)
  (bus : K → I) (duration : K → Nat) (owner : I)

/-- The peak is the least channel budget that covers every finite window. -/
theorem peakDemand_le_iff (limit : Nat) :
    (onBus keys cycle bus duration owner).peakDemand ≤ limit ↔
      ∀ w, (Booking.channels owner (Cadence.bookings cycle keys bus duration w)).length ≤ limit := by
  simp only [Cadence.channels_iff,← onBus_demand]
  let m := onBus keys cycle bus duration owner
  constructor
  · exact fun h _ t _ => Nat.le_trans (m.peakDemand_spec t) h
  · intro h
    exact h ⟨m.peakTick,m.peakTick+1,by omega⟩ m.peakTick (by simp [Window.active])

end Bus
end Mix

namespace Timing
variable {K I : Type} [DecidableEq K] [DecidableEq I] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat) (owner : I)

/-- A channel budget covers every finite playback window exactly when
it covers the peak of the unbounded schedule. -/
theorem peakDemand_le_iff (limit : Nat) :
    timing.peakDemand keys bus duration owner ≤ limit ↔
      ∀ w, (Booking.channels owner (timing.bookings keys bus duration w)).length ≤ limit := by
  simp only [channels_iff]
  constructor
  · exact fun h _ t _ => Nat.le_trans (timing.peakDemand_spec keys bus duration owner t) h
  · intro h
    let t := timing.peakTick keys bus duration owner
    exact h ⟨t,t+1,by omega⟩ t (by simp [Window.active])

end Timing
end Gamelib.Cadence
