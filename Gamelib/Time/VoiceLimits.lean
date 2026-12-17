import Gamelib.Time.VoiceLimits.Repair
import Gamelib.Time.VoiceStealing
import Gamelib.Time.Voices.Allocation

/-! Compute capacity checks for priority and replacement policies. -/

namespace Gamelib.VoicePool

namespace Allocation
variable {I T : Type} (rule : Allocation T) [DecidableEq I] (bus : I)
  (bookings : List (Booking I T))

theorem durations_full {k : Nat} (large : required bus bookings ≤ k) :
    traceDurations bus bookings (rule.frames (prepare bus bookings) k) =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  cases rule with
  | priority rank => exact (VoicePool.mk k rank).durations_full bus bookings large
  | stealing score => exact (Stealing.mk k score).durations_full bus bookings large

variable (test : List (Voice T × Nat) → Bool)

/-- Simulate once per size below peak. At peak every voice plays in full. -/
def limits : Limits :=
  let schedule := prepare bus bookings
  let play := fun k => traceDurations bus bookings (rule.frames schedule k)
  ⟨((List.range (required bus bookings)).map fun k => test (play k)).toArray,
    test ((requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start))⟩

theorem limits_passes (k : Nat) :
    (rule.limits bus bookings test).passes k =
      test (traceDurations bus bookings (rule.frames (prepare bus bookings) k)) := by
  by_cases small : k < required bus bookings
  · simp [limits,Limits.passes,List.getElem?_range small]
  have large := Nat.le_of_not_gt small
  rw [Limits.passes_of_peak _ (by simpa [limits] using large),rule.durations_full bus bookings large]
  rfl

end Allocation
end Gamelib.VoicePool
