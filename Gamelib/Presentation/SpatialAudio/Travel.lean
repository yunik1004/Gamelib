import Gamelib.Core.Quadratic
import Gamelib.Core.Threshold.Basic
import Gamelib.Space.Rigid

/-! Compute direct arrival times for fixed and moving listeners. -/

namespace Gamelib

/-- Absolute arrival ticks at the left and right ears. -/
structure EarArrival where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

/-- Direct propagation at constant speed. The emission point stays fixed.
The ears lie on either side of the listening point along local X. -/
structure SoundTravel where
  speed : Rat
  halfSpan : Rat := 0
  positive : 0 < speed := by decide +kernel
  nonneg : 0 ≤ halfSpan := by decide +kernel
  deriving DecidableEq, Repr

namespace SoundTravel
variable (sound : SoundTravel)

private def reachSq (n : Nat) : Rat :=
  let d := (n : Rat) * sound.speed
  d*d

private theorem reach_mono {i j : Nat} (le : i ≤ j) :
    sound.reachSq i ≤ sound.reachSq j := by
  have pos := Rat.le_of_lt sound.positive
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) pos
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg Rat.natCast_nonneg pos))
    (Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg Rat.natCast_nonneg pos))

-- The larger of one and the squared distance bounds the distance itself.
private def upper (d : Rat) := (max 1 d / sound.speed).ceil.toNat

private theorem upper_reaches (d : Rat) : d ≤ sound.reachSq (sound.upper d) := by
  have bound (n : Nat) : sound.upper d ≤ n ↔ max 1 d ≤ (n : Rat)*sound.speed := by
    rw [upper,Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,← Rat.not_lt,
      Rat.lt_div_iff sound.positive,Rat.not_lt]
  have h := (bound _).mp (Nat.le_refl (sound.upper d))
  let x := (sound.upper d : Rat)*sound.speed
  have one : 1 ≤ x := by unfold x; simp only [Rat.max_def] at h; grind
  have le : d ≤ x := by unfold x; simp only [Rat.max_def] at h; grind
  have mul := Rat.mul_le_mul_of_nonneg_right one (show 0 ≤ x by grind)
  rw [Rat.one_mul] at mul
  exact Rat.le_trans le mul

/-- First elapsed tick whose travel distance covers the offset.
A coincident source has zero delay. -/
def delay (offset : Vector3) : Nat :=
  Threshold.least (fun n => offset.normSq ≤ sound.reachSq n) (sound.upper offset.normSq)

theorem delay_le_iff (offset : Vector3) (n : Nat) :
    sound.delay offset ≤ n ↔
      offset.normSq ≤ ((n : Rat)*sound.speed)*((n : Rat)*sound.speed) := by
  have spec := Threshold.least_spec (fun k => decide (offset.normSq ≤ sound.reachSq k))
    (fun k => offset.normSq ≤ sound.reachSq k) (by simp)
    (fun ok le => Rat.le_trans ok (sound.reach_mono le)) _ (sound.upper_reaches offset.normSq)
  exact ⟨fun le => Rat.le_trans spec.1 (sound.reach_mono le),spec.2 n⟩

theorem delay_mono {a b : Vector3} (le : a.normSq ≤ b.normSq) :
    sound.delay a ≤ sound.delay b :=
  (sound.delay_le_iff a _).mpr
    (Rat.le_trans le ((sound.delay_le_iff b _).mp (Nat.le_refl _)))

/-- First arrival at each ear for a source offset expressed in listener
coordinates. Positive X points right. -/
def arrivals (offset : Vector3) (emitted : Nat) : EarArrival :=
  ⟨emitted + sound.delay ⟨offset.x+sound.halfSpan,offset.y,offset.z⟩,
   emitted + sound.delay ⟨offset.x-sound.halfSpan,offset.y,offset.z⟩⟩

/-- The nearer ear receives the signal no later than the farther one.
Rounding to whole ticks can give equal arrival times. -/
theorem right_first (offset : Vector3) (emitted : Nat) (side : 0 ≤ offset.x) :
    (sound.arrivals offset emitted).right ≤ (sound.arrivals offset emitted).left := by
  apply Nat.add_le_add_left
  apply sound.delay_mono
  have := Rat.mul_nonneg side sound.nonneg
  simp only [Vector3.normSq]
  grind

theorem left_first (offset : Vector3) (emitted : Nat) (side : offset.x ≤ 0) :
    (sound.arrivals offset emitted).left ≤ (sound.arrivals offset emitted).right := by
  apply Nat.add_le_add_left
  apply sound.delay_mono
  have := Rat.mul_nonneg (show 0 ≤ -offset.x by grind) sound.nonneg
  simp only [Vector3.normSq]
  grind

/-- Whether a listener has been reached at elapsed time `t`. The offset
points from the initial listener position to the emission point. -/
def InRange (offset velocity : Vector3) (t : Rat) : Prop :=
  let d := offset - ⟨velocity.x*t,velocity.y*t,velocity.z*t⟩
  d.normSq ≤ (sound.speed*t)*(sound.speed*t)

private def gap (offset velocity : Vector3) : Quadratic :=
  ⟨velocity.normSq - sound.speed*sound.speed,
   -2*(offset.x*velocity.x + offset.y*velocity.y + offset.z*velocity.z),offset.normSq⟩

private theorem gap_iff (offset velocity : Vector3) (t : Rat) :
    (sound.gap offset velocity).value t ≤ 0 ↔ sound.InRange offset velocity t := by
  simp only [gap,Quadratic.value,InRange,Vector3.normSq,Vector3.sub_eq]
  grind

/-- First elapsed tick by which a straight-moving listener encounters the
wave, and a rational elapsed time in range. The witness may follow entry.
A fast listener can pass through the wave between consecutive ticks. -/
def movingDelay (offset velocity : Vector3) (cap : Nat) :=
  (sound.gap offset velocity).firstNonpositive cap

theorem movingDelay_spec (offset velocity : Vector3) (cap : Nat) :
    let hit := fun (n : Nat) (t : Rat) => 0 ≤ t ∧ t ≤ n ∧ sound.InRange offset velocity t
    match sound.movingDelay offset velocity cap with
    | none => ¬ ∃ t, hit cap t
    | some (n,t) => hit n t ∧ n ≤ cap ∧ ∀ k, (∃ s, hit k s) → n ≤ k := by
  have spec := (sound.gap offset velocity).firstNonpositive_spec cap
  simp only [gap_iff] at spec
  unfold movingDelay
  cases e : (sound.gap offset velocity).firstNonpositive cap with
  | none => rw [e] at spec; exact spec cap (Nat.le_refl _)
  | some pair => cases pair; rw [e] at spec; exact spec

/-- A stationary listener gives the same delay as the unbounded search
whenever the deadline permits that delay. -/
theorem movingDelay_stationary (offset : Vector3) (cap : Nat) :
    (sound.movingDelay offset ⟨0,0,0⟩ cap).map Prod.fst =
      if sound.delay offset ≤ cap then some (sound.delay offset) else none := by
  have eq (n : Nat) : (∃ t : Rat, 0 ≤ t ∧ t ≤ n ∧ sound.InRange offset ⟨0,0,0⟩ t) ↔
      sound.delay offset ≤ n := by
    rw [delay_le_iff]
    have same (t : Rat) : sound.InRange offset ⟨0,0,0⟩ t ↔
        offset.normSq ≤ (t*sound.speed)*(t*sound.speed) := by
      simp only [InRange,Vector3.sub_eq,Vector3.normSq]
      grind
    constructor
    · rintro ⟨t,lo,hi,hit⟩
      have pos := Rat.le_of_lt sound.positive
      have le := Rat.mul_le_mul_of_nonneg_right hi pos
      apply Rat.le_trans ((same t).mp hit)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le (Rat.mul_nonneg lo pos))
        (Rat.mul_le_mul_of_nonneg_left le (Rat.mul_nonneg Rat.natCast_nonneg pos))
    · exact fun h => ⟨n,Rat.natCast_nonneg,Rat.le_refl,(same _).mpr h⟩
  have spec := sound.movingDelay_spec offset ⟨0,0,0⟩ cap
  cases h : sound.movingDelay offset ⟨0,0,0⟩ cap with
  | none =>
    rw [h] at spec
    rw [ite_eq_right (fun le => spec ((eq cap).mpr le))]
    rfl
  | some pair =>
    obtain ⟨n,t⟩ := pair
    rw [h] at spec
    obtain ⟨hit,le,best⟩ := spec
    have lower := (eq n).mp ⟨t,hit⟩
    have upper := best (sound.delay offset) ((eq _).mpr (Nat.le_refl _))
    simp [Nat.le_trans lower le,Nat.le_antisymm upper lower]

/-- Absolute arrival ticks for ears moving at a shared velocity with fixed
orientation. Each ear can independently miss the elapsed deadline. -/
def movingArrivals (offset velocity : Vector3) (emitted cap : Nat) : Option Nat × Option Nat :=
  let arrival := fun (x : Rat) =>
    (sound.movingDelay ⟨x,offset.y,offset.z⟩ velocity cap).map fun result => emitted + result.1
  (arrival (offset.x+sound.halfSpan),arrival (offset.x-sound.halfSpan))

end SoundTravel

end Gamelib
