import Gamelib.Time.VoiceStealing

namespace Gamelib.VoicePool

/-- Store one verdict per capacity below peak demand and one for all larger pools. -/
structure Limits where
  below : Array Bool
  atPeak : Bool
  deriving Repr, DecidableEq

namespace Limits
variable (limits : Limits)

def passes (capacity : Nat) : Bool := limits.below[capacity]?.getD limits.atPeak

theorem passes_of_peak {k : Nat} (large : limits.below.size ≤ k) :
    limits.passes k = limits.atPeak := by
  simp [passes,Array.getElem?_eq_none large]

/-- The smallest passing capacity. Larger pools can fail. -/
def minimum := (List.range (limits.below.size+1)).find? limits.passes

theorem minimum_spec :
    match limits.minimum with
    | none => ∀ k, ¬ limits.passes k
    | some n => limits.passes n ∧ ∀ k, limits.passes k → n ≤ k :=
  leastThroughPeak _ _ fun _ large =>
    (limits.passes_of_peak (Nat.le_refl _)).trans (limits.passes_of_peak large).symm

/-- The smallest capacity from which every larger pool also passes. -/
def safeFrom : Option Nat :=
  if limits.atPeak then
    let failed := (List.range limits.below.size).filter fun n => !limits.passes n
    some (failed.max?.map Nat.succ |>.getD 0)
  else none

theorem safeFrom_spec :
    match limits.safeFrom with
    | none => ∀ n, ∃ k ≥ n, ¬ limits.passes k
    | some n => (∀ k ≥ n, limits.passes k) ∧ ∀ m, (∀ k ≥ m, limits.passes k) → n ≤ m := by
  cases peak : limits.atPeak with
  | false =>
    simp only [safeFrom,peak,Bool.false_eq_true,↓reduceIte]
    intro n
    exact ⟨max n limits.below.size,Nat.le_max_left ..,by
      rw [limits.passes_of_peak (Nat.le_max_right ..),peak]; decide⟩
  | true =>
    let failed := (List.range limits.below.size).filter fun n => !limits.passes n
    have bad (k : Nat) : k ∈ failed ↔ ¬ limits.passes k := by
      by_cases small : k < limits.below.size
      · simp [failed,small]
      simp [failed,small,limits.passes_of_peak (Nat.le_of_not_gt small),peak]
    simp only [safeFrom,peak,↓reduceIte]
    cases h : failed.max? with
    | none =>
      refine ⟨fun k _ => ?_,fun _ _ => Nat.zero_le _⟩
      have no := bad k
      rw [List.max?_eq_none_iff.mp h] at no
      simpa using no
    | some n =>
      obtain ⟨mem,le⟩ := List.max?_eq_some_iff.mp h
      change (∀ k ≥ n+1, limits.passes k) ∧ ∀ m, (∀ k ≥ m, limits.passes k) → n+1 ≤ m
      constructor
      · intro k high
        cases pass : limits.passes k with
        | true => rfl
        | false =>
          have := le k ((bad k).mpr (by simp [pass]))
          omega
      · intro m good
        exact Nat.lt_of_not_ge fun ge => (bad n).mp mem (good n ge)

/-- Require one pool size to work for both checks, even with different peaks. -/
def intersect (other : Limits) : Limits :=
  let peak := max limits.below.size other.below.size
  ⟨((List.range peak).map fun k => limits.passes k && other.passes k).toArray,
    limits.atPeak && other.atPeak⟩

theorem intersect_passes (other : Limits) (k : Nat) :
    (limits.intersect other).passes k = (limits.passes k && other.passes k) := by
  by_cases small : k < max limits.below.size other.below.size
  · simp [intersect,passes,List.getElem?_range small]
  rw [passes_of_peak _ (by simp [intersect]; omega),
    limits.passes_of_peak (by omega),other.passes_of_peak (by omega)]
  rfl

/-- Combine independent scenes or language tracks that use the same pool size. -/
def shared (checks : List Limits) : Limits :=
  checks.foldl intersect ⟨#[],true⟩

theorem shared_passes (checks : List Limits) (k : Nat) :
    (shared checks).passes k ↔ ∀ c ∈ checks, c.passes k := by
  suffices ∀ base : Limits, (checks.foldl intersect base).passes k ↔
      base.passes k ∧ ∀ c ∈ checks, c.passes k by
    simpa [shared,passes] using this ⟨#[],true⟩
  induction checks with
  | nil => simp
  | cons c cs ih =>
    intro base
    rw [List.foldl_cons,ih,intersect_passes]
    simp [and_assoc]

end Limits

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
