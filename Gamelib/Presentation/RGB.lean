import Gamelib.Core.Minimum

/-! Match byte colors to swatches and compute relative luminance with a caller-supplied decoder. -/

namespace Gamelib

/-- Red, green and blue channel codes in the inclusive range 0 to 255. -/
structure RGB where
  red : UInt8
  green : UInt8
  blue : UInt8
  deriving DecidableEq, Repr

/-- Relative luminance from three linear-light channels in the sRGB primaries. -/
def RGB.weighted (r g b : Rat) := 2126/10000 * r + 7152/10000 * g + 722/10000 * b

/-- The caller decodes each byte to linear light in the sRGB primaries.
Reject out-of-range channels before weighting them. -/
def RGB.relativeLuminance (color : RGB) (linear : UInt8 → Rat) : Option Rat :=
  let r := linear color.red
  let g := linear color.green
  let b := linear color.blue
  if 0 ≤ r && r ≤ 1 && 0 ≤ g && g ≤ 1 && 0 ≤ b && b ≤ 1 then
    some (weighted r g b)
  else none

theorem RGB.relativeLuminance_bounds (color : RGB) (linear : UInt8 → Rat) {y : Rat}
    (ok : color.relativeLuminance linear = some y) : 0 ≤ y ∧ y ≤ 1 := by
  simp [relativeLuminance,weighted] at ok
  grind

namespace RGB

private def channelDistanceSq (x y : UInt8) : Nat :=
  ((x.toNat : Int) - y.toNat).natAbs ^ 2

/-- Sum the squared differences of the three byte codes. This measures edits to
stored RGB values. It does not estimate perceptual difference or contrast. -/
def distanceSq (a b : RGB) : Nat :=
  channelDistanceSq a.red b.red + channelDistanceSq a.green b.green +
    channelDistanceSq a.blue b.blue

@[simp] theorem distanceSq_eq_zero (a b : RGB) : a.distanceSq b = 0 ↔ a = b := by
  cases a
  cases b
  simp [distanceSq,channelDistanceSq,Nat.pow_eq_zero,Int.natAbs_eq_zero,
    Int.sub_eq_zero,Int.ofNat_inj,UInt8.toNat_inj,and_assoc]

variable (color : RGB) (swatches : List RGB)

/-- Select the first swatch minimizing squared RGB distance. An empty list gives none. -/
def nearest? : Option RGB := swatches.minOn? color.distanceSq

theorem nearest?_spec :
    match color.nearest? swatches with
    | none => swatches = []
    | some c => c ∈ swatches ∧ ∀ x ∈ swatches, color.distanceSq c ≤ color.distanceSq x := by
  unfold nearest?
  cases hit : swatches.minOn? color.distanceSq <;>
    simpa only [hit,List.eq_nil_iff_forall_not_mem] using minOn?_spec color.distanceSq swatches

/-- At the minimum distance, select the first swatch in the original list. -/
theorem nearest?_first {c : RGB} (hit : color.nearest? swatches = some c) :
    swatches.find? (fun x => color.distanceSq x == color.distanceSq c) = some c :=
  minOn?_first hit

/-- A swatch wins exactly when its distance is minimal and no earlier swatch ties it. -/
theorem nearest?_eq_some_iff (c : RGB) :
    color.nearest? swatches = some c ↔
      (∀ x ∈ swatches, color.distanceSq c ≤ color.distanceSq x) ∧
      swatches.find? (fun x => color.distanceSq x == color.distanceSq c) = some c :=
  minOn?_eq_some_iff color.distanceSq swatches c

theorem nearest?_eq_self_iff : color.nearest? swatches = some color ↔ color ∈ swatches := by
  have spec := color.nearest?_spec swatches
  cases hit : color.nearest? swatches with
  | none => rw [hit] at spec; simp [show swatches = [] from spec]
  | some c =>
    rw [hit] at spec
    constructor
    · rintro ⟨⟩
      exact spec.1
    · intro mem
      have best := spec.2 color mem
      rw [(distanceSq_eq_zero color color).mpr rfl,Nat.le_zero,distanceSq_eq_zero] at best
      exact congrArg some best.symm

/-- Reject the closest swatch when its squared distance exceeds the inclusive limit.
A limit of zero requires an exact match. -/
def nearestWithin? (maxDistanceSq : Nat) : Option RGB :=
  (color.nearest? swatches).filter fun x => color.distanceSq x ≤ maxDistanceSq

theorem nearestWithin?_isSome_iff (maxDistanceSq : Nat) :
    (color.nearestWithin? swatches maxDistanceSq).isSome ↔
      ∃ x ∈ swatches, color.distanceSq x ≤ maxDistanceSq := by
  have spec := color.nearest?_spec swatches
  unfold nearestWithin?
  cases hit : color.nearest? swatches with
  | none => rw [hit] at spec; simp [show swatches = [] from spec]
  | some c =>
    rw [hit] at spec
    simp only [Option.isSome_filter,Option.any_some,decide_eq_true_eq]
    exact ⟨fun h => ⟨c,spec.1,h⟩,fun ⟨x,mem,h⟩ => Nat.le_trans (spec.2 x mem) h⟩

@[simp] theorem nearestWithin?_zero :
    (color.nearestWithin? swatches 0).isSome ↔ color ∈ swatches := by
  simp [nearestWithin?_isSome_iff]

end RGB

end Gamelib
