import Gamelib.Core.NatRange
import Gamelib.Time.Voices.Measurement
import Gamelib.Time.Voices.Playback

/-! Use peak demand to bound the search for a pool size. -/

namespace Gamelib.VoicePool

variable {I T : Type}
variable (pool : VoicePool T)
variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

/-- Once every request fits, all higher limits give the same durations. -/
theorem durations_full (enough : required bus bookings ≤ pool.limit) :
    pool.durations bus bookings =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  have no := (pool.firstLoss_none_iff bus bookings).mpr enough
  rw [firstLoss_eq] at no
  apply traceDurations_full bus bookings (trace := pool.frames bus bookings)
  intro f mem
  simpa using List.find?_eq_none.mp no f mem

/-- A check that stabilizes at peak demand can be decided by testing
capacities through the peak, even if it fails again after a success. -/
theorem leastThroughPeak (peak : Nat) (passes : Nat → Bool)
    (stable : ∀ k, peak ≤ k → passes peak = passes k) :
    match (List.range (peak + 1)).find? passes with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  have spec := NatRange.find_stable passes peak stable
  rwa [NatRange.find_zero_eq] at spec

end Gamelib.VoicePool
