import Gamelib.Core.NatRange
import Gamelib.Time.Voices.CapacityMatch

/-! Combine capacity checks and choose a pool size consistent with recorded scenes. -/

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
def minimum := NatRange.find? limits.passes 0 (limits.below.size+1)

theorem minimum_spec :
    match limits.minimum with
    | none => ∀ k, ¬ limits.passes k
    | some n => limits.passes n ∧ ∀ k, limits.passes k → n ≤ k :=
  NatRange.find_stable _ _ fun _ large =>
    (limits.passes_of_peak (Nat.le_refl _)).trans (limits.passes_of_peak large).symm

/-- The smallest capacity from which every larger pool also passes. -/
def safeFrom : Option Nat :=
  if limits.atPeak then
    let lastFailure := NatRange.findRev? (fun n => !limits.passes n) 0 limits.below.size
    some (lastFailure.map Nat.succ |>.getD 0)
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
    rw [NatRange.findRev_eq_max,← List.range_eq_range']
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

/-- Find the smallest passing capacity compatible with a recording. An exact
count needs one lookup. A lower bound skips every smaller capacity and tests
the constant tail at most once. -/
def minimumMatching : CapacityMatch → Option Nat
  | .exact k => if limits.passes k then some k else none
  | .atLeast n =>
    (NatRange.find? (fun i => limits.passes (n+i)) 0 (limits.below.size - n + 1)).map (n+·)

theorem minimumMatching_spec (recorded : CapacityMatch) :
    match limits.minimumMatching recorded with
    | none => ∀ k, recorded.accepts k → ¬ limits.passes k
    | some n => recorded.accepts n ∧ limits.passes n ∧
        ∀ k, recorded.accepts k → limits.passes k → n ≤ k := by
  cases recorded with
  | exact n =>
    cases h : limits.passes n <;> simp [minimumMatching,CapacityMatch.accepts,h]
  | atLeast n =>
    have spec := NatRange.find_stable (fun i => limits.passes (n+i))
      (limits.below.size - n) (by
        intro k large
        rw [limits.passes_of_peak (by omega),limits.passes_of_peak (by omega)])
    rw [minimumMatching]
    cases h : NatRange.find? (fun i => limits.passes (n+i)) 0 (limits.below.size - n + 1) with
    | none =>
      rw [h] at spec
      intro k accepted
      have le : n ≤ k := of_decide_eq_true accepted
      simpa [Nat.add_sub_of_le le] using spec (k-n)
    | some i =>
      rw [h] at spec
      refine ⟨by simp [CapacityMatch.accepts],spec.1,?_⟩
      intro k accepted ok
      have le : n ≤ k := of_decide_eq_true accepted
      have := spec.2 (k-n) (by simpa [Nat.add_sub_of_le le] using ok)
      change n + i ≤ k
      omega

end Limits
end Gamelib.VoicePool
