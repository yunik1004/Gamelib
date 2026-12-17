import Gamelib.Space.Crossing.Gate

/-! Place finite gate crossings on the clock of a sampled movement. -/

namespace Gamelib.Crossing

/-- A position in the plane at an absolute time. -/
abbrev Sample := Timed Rat (Rat × Rat)

variable {E : Type} (mode : Crossing) (a b : Sample) (gates : List (Gate E))

/-- Report absolute crossing times for linear motion from `a` to `b`.
Supply increasing sample times for chronological output. -/
def sweepLeg : Timeline Rat E :=
  (mode.sweepGates a.event b.event gates).map fun hit =>
    ⟨a.atTime + hit.atTime * (b.atTime - a.atTime),hit.event⟩

variable (forward : a.atTime < b.atTime)
include forward

theorem sweepLeg_ordered :
    (mode.sweepLeg a b gates).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  rw [sweepLeg,List.pairwise_map,sweepGates]
  apply List.Pairwise.imp _ (mode.sweep_ordered _ _)
  intro x y le
  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right le
    (show 0 ≤ b.atTime - a.atTime by grind))

variable {x : Timed Rat E} (mem : x ∈ mode.sweepLeg a b gates)
include mem

/-- A shared sample belongs to the ending leg in reach mode and the starting
leg in exceed mode. -/
theorem sweepLeg_strict :
    match mode with
    | .reach => a.atTime < x.atTime ∧ x.atTime ≤ b.atTime
    | .exceed => a.atTime ≤ x.atTime ∧ x.atTime < b.atTime := by
  obtain ⟨hit,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨_,_,_,found,_⟩,_⟩ := (mode.mem_sweepGates_iff _ _ gates none hit).mp h
  have bounds := mode.fraction_bounds found
  have pos : 0 < b.atTime - a.atTime := by grind
  cases mode
  · have lo := Rat.mul_lt_mul_of_pos_right bounds.1 pos
    have hi := Rat.mul_le_mul_of_nonneg_right bounds.2 (Rat.le_of_lt pos)
    grind
  · have lo := Rat.mul_le_mul_of_nonneg_right bounds.1 (Rat.le_of_lt pos)
    have hi := Rat.mul_lt_mul_of_pos_right bounds.2 pos
    grind

theorem sweepLeg_bounds : a.atTime ≤ x.atTime ∧ x.atTime ≤ b.atTime := by
  have := mode.sweepLeg_strict a b gates forward mem
  cases mode <;> grind

end Gamelib.Crossing
