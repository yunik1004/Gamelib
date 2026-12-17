import Gamelib.Core.NatRange
import Gamelib.Time.Voices.Durations
import Gamelib.Time.VoiceStealing.Playback

/-! Size a pool for sequential admission and protected voices. -/

namespace Gamelib.VoicePool.Stealing

variable {T : Type} (policy : Stealing T) {I : Type} [DecidableEq I] (bus : I)
  (bookings : List (Booking I T))

/-- At peak capacity no request has to compete, regardless of protection rules. -/
theorem durations_full (enough : required bus bookings ≤ policy.limit) :
    policy.durations bus bookings =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  apply traceDurations_full
  intro f mem
  by_cases loss : f.lost = []
  · exact loss
  have room := Nat.le_trans
    ((policy.follows_frames bus bookings).frame_le_required bus bookings mem) enough
  rw [List.length_append,policy.full_of_loss _ mem loss] at room
  exact List.length_eq_zero_iff.mp (by omega)

variable (score : Voice T → Voice T → Option Nat)
  (test : List (Voice T × Nat) → Bool)

/-- Test capacities in ascending order using the same start batches.
The check sees durations in booking order, including rejected requests. -/
def leastForDurations : Option Nat :=
  let schedule := prepare bus bookings
  NatRange.find? (fun k =>
    test (traceDurations bus bookings ((Stealing.mk k score).frames schedule))) 0 (required bus bookings + 1)

theorem leastForDurations_spec :
    let passes := fun k => test ((Stealing.mk k score).durations bus bookings)
    match leastForDurations bus bookings score test with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  intro passes
  apply NatRange.find_stable passes (required bus bookings)
  intro k le
  unfold passes
  rw [durations_full _ _ _ (Nat.le_refl _),durations_full _ _ _ le]

variable (need : Voice T → Nat)

/-- Return the smallest passing limit or the first impossible playback request. -/
def minimumFor (rank : Voice T → Voice T → Option Nat) : Except (Voice T) Nat :=
  match (requests bus bookings).find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v => .error v
  | none =>
    let passes := fun rows : List (Voice T × Nat) =>
      (rows.filter fun (v,n) => n < need v).isEmpty
    .ok ((leastForDurations bus bookings rank passes).getD (required bus bookings))

theorem minimumFor_spec (rank : Voice T → Voice T → Option Nat) :
    match minimumFor bus bookings need rank with
    | .error v => v ∈ requests bus bookings ∧ v.slot.stop - v.slot.start < need v ∧
        ∀ k, ¬ (Stealing.mk k rank).Meets bus bookings need
    | .ok n => (Stealing.mk n rank).Meets bus bookings need ∧
        ∀ k, (Stealing.mk k rank).Meets bus bookings need → n ≤ k := by
  unfold minimumFor
  cases hit : (requests bus bookings).find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v =>
    have mem := List.mem_of_find?_eq_some hit
    have long := List.find?_some hit
    simp only [decide_eq_true_eq] at long
    refine ⟨mem,long,fun k ok => ?_⟩
    have heard := ok v mem v.slot.stop (Nat.le_of_lt v.slot.ordered) (by omega)
    have active := ((Stealing.mk k rank).follows_frames bus bookings).snapshot_iff
      bus bookings v mem v.slot.stop
    simp [Window.active] at active
    contradiction
  | none =>
    let passes := fun rows : List (Voice T × Nat) =>
      (rows.filter fun (v,n) => n < need v).isEmpty
    have spec := leastForDurations_spec bus bookings rank passes
    simp only [passes,List.isEmpty_iff] at spec
    simp only [← shortfalls_empty_iff,shortfalls]
    cases h : leastForDurations bus bookings rank passes with
    | some n =>
      rw [show leastForDurations bus bookings rank _ = some n from h] at spec
      exact spec
    | none =>
      rw [show leastForDurations bus bookings rank _ = none from h] at spec
      exfalso
      apply spec (required bus bookings)
      rw [durations_full _ _ _ (Nat.le_refl _),List.filter_eq_nil_iff]
      rintro _ m
      obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
      exact List.find?_eq_none.mp hit v mem

end Gamelib.VoicePool.Stealing
