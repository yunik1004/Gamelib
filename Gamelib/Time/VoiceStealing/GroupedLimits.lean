import Gamelib.Time.VoiceStealing.Grouped
import Gamelib.Time.VoiceLimits.Basic
import Gamelib.Time.Voices.Playback

/-! Size a shared voice pool while holding group limits and replacement scores fixed. -/

namespace Gamelib.VoicePool.Grouped

variable {T G I : Type} (p : Grouped T G) [DecidableEq G] [DecidableEq I] (bus : I)
  (bookings : List (Booking I T))

/-- At peak demand, further increases to the bus cannot change playback or
loss order. Group limits can still interrupt or reject requests. -/
theorem frames_stable {k : Nat} (large : required bus bookings ≤ k) :
    (p.withCapacity (required bus bookings)).frames (prepare bus bookings) =
      (p.withCapacity k).frames (prepare bus bookings) := by
  let peak := p.withCapacity (required bus bookings)
  exact Admission.frames_congr peak.admit (p.withCapacity k).admit (prepare bus bookings)
    (required bus bookings) peak.admit_perm
    (fun _ mem => (peak.follows_frames bus bookings).frame_le_required bus bookings mem)
    (fun active v small => p.admit_withCapacity_eq _ _ active v small (Nat.lt_of_lt_of_le small large))

theorem durations_stable {k : Nat} (large : required bus bookings ≤ k) :
    (p.withCapacity (required bus bookings)).durations bus bookings =
      (p.withCapacity k).durations bus bookings := by
  unfold durations
  rw [p.frames_stable bus bookings large]

/-- Check complete playback traces at every size below peak demand and
once at peak. The check can inspect survivors, interruptions and loss order. -/
def frameLimits (check : List (Frame T) → Bool) : Limits :=
  let schedule := prepare bus bookings
  let peak := required bus bookings
  let passes := fun k => check ((p.withCapacity k).frames schedule)
  ⟨((List.range peak).map passes).toArray,passes peak⟩

theorem frameLimits_passes (check : List (Frame T) → Bool) (k : Nat) :
    (p.frameLimits bus bookings check).passes k =
      check ((p.withCapacity k).frames (prepare bus bookings)) := by
  by_cases small : k < required bus bookings
  · simp [frameLimits,Limits.passes,List.getElem?_range small]
  have large := Nat.le_of_not_gt small
  rw [Limits.passes_of_peak _ (by simpa [frameLimits] using large),← p.frames_stable bus bookings large]
  rfl

variable (test : List (Voice T × Nat) → Bool)

/-- Check playback durations in booking order. Simulate the peak too,
since group limits still apply even with room on the bus. -/
def limits : Limits :=
  p.frameLimits bus bookings fun trace => test (traceDurations bus bookings trace)

theorem limits_passes (k : Nat) :
    (p.limits bus bookings test).passes k =
      test ((p.withCapacity k).durations bus bookings) :=
  p.frameLimits_passes bus bookings (fun trace => test (traceDurations bus bookings trace)) k

/-- Try capacities from zero through peak demand, stopping at the first
success. The check sees playback ticks in booking order, including zeros. -/
def leastForDurations : Option Nat :=
  let schedule := prepare bus bookings
  NatRange.find? (fun k =>
    test (traceDurations bus bookings ((p.withCapacity k).frames schedule)))
    0 (required bus bookings + 1)

theorem leastForDurations_spec :
    let passes := fun k => test ((p.withCapacity k).durations bus bookings)
    match p.leastForDurations bus bookings test with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  intro passes
  apply NatRange.find_stable passes (required bus bookings)
  exact fun _ large => congrArg test (p.durations_stable bus bookings large)

/-- The early-exit search and the full capacity table choose the same minimum. -/
theorem leastForDurations_eq_minimum :
    p.leastForDurations bus bookings test = (p.limits bus bookings test).minimum := by
  unfold Limits.minimum
  rw [show (p.limits bus bookings test).below.size = required bus bookings by
    simp [limits,frameLimits]]
  rw [show (p.limits bus bookings test).passes =
      fun k => test ((p.withCapacity k).durations bus bookings) from
    funext (p.limits_passes bus bookings test)]
  rfl

variable (need : Voice T → Nat)

/-- Least shared capacity that meets every requested duration. Return
`none` if no pool size works with these group limits and scores. -/
def minimumFor : Option Nat :=
  p.leastForDurations bus bookings fun rows =>
    (rows.filter fun (v,n) => n < need v).isEmpty

theorem minimumFor_spec :
    match p.minimumFor bus bookings need with
    | none => ∀ k, ¬ (p.withCapacity k).Meets bus bookings need
    | some n => (p.withCapacity n).Meets bus bookings need ∧
        ∀ k, (p.withCapacity k).Meets bus bookings need → n ≤ k := by
  let passes := fun rows : List (Voice T × Nat) =>
    (rows.filter fun (v,n) => n < need v).isEmpty
  have iff (k : Nat) : passes ((p.withCapacity k).durations bus bookings) ↔
      (p.withCapacity k).Meets bus bookings need := by
    rw [← shortfalls_empty_iff]
    exact List.isEmpty_iff
  have spec := p.leastForDurations_spec bus bookings passes
  unfold minimumFor
  cases h : p.leastForDurations bus bookings passes <;> simp only [h,iff] at spec ⊢ <;> exact spec

end Gamelib.VoicePool.Grouped
