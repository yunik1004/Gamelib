import Gamelib.Space.UnitDirection
import Gamelib.Core.Foundation.Sum

/-! Evaluate spotlight visibility, scalar illumination and perspective lens settings. -/

namespace Gamelib

/-- Intensity is the maximum linear contribution. At the falloff radius the
contribution drops to half. The cone includes its minimum cosine. -/
structure Spotlight where
  position : Vector3
  axis : UnitDirection
  cutoff : Rat
  intensity : Rat
  radius : Rat
  valid : -1 ≤ cutoff ∧ cutoff ≤ 1 ∧ 0 ≤ intensity ∧ 0 < radius := by decide +kernel
  deriving Repr, DecidableEq

namespace Spotlight
variable (light : Spotlight) (blockers : List Box3) (point : Vector3)

/-- Test closed shadow casters on the direct segment. Omit a receiver's own
geometry when it should not shadow itself. -/
def shadowed : Bool :=
  blockers.any fun box => (box.clipSegment light.position point).isSome

theorem shadowed_iff :
    light.shadowed blockers point ↔ ∃ box ∈ blockers, ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
      box.ContainsPoint (light.position.lerp point t) := by
  simp only [shadowed,List.any_eq_true,Box3.clipSegment_isSome]

/-- Use a softened inverse-square falloff. The light position itself has
full intensity unless occluded. No surface normal or material enters this sample. -/
def sample : Rat :=
  let offset := point - light.position
  let r2 := light.radius * light.radius
  if light.shadowed blockers point then 0
  else if (UnitDirection.ofVector offset).all fun d => (light.axis.cosine d).atLeast light.cutoff
    then light.intensity * (r2 / (r2 + offset.normSq))
    else 0

theorem sample_bounds : 0 ≤ light.sample blockers point ∧
    light.sample blockers point ≤ light.intensity := by
  have intensity := light.valid.2.2.1
  have pos := Rat.mul_pos light.valid.2.2.2 light.valid.2.2.2
  have d := (point-light.position).normSq_nonneg
  have total : 0 < light.radius*light.radius + (point-light.position).normSq := by grind
  have bounds : 0 ≤ light.radius*light.radius / (light.radius*light.radius +
      (point-light.position).normSq) ∧ light.radius*light.radius /
      (light.radius*light.radius + (point-light.position).normSq) ≤ 1 := by
    rw [← Rat.not_lt,Rat.div_lt_iff total,← Rat.not_lt,Rat.lt_div_iff total]
    grind
  unfold sample
  dsimp only
  split
  · exact ⟨Rat.le_refl,intensity⟩
  split
  · exact ⟨Rat.mul_nonneg intensity bounds.1,by
      simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left bounds.2 intensity⟩
  · exact ⟨Rat.le_refl,intensity⟩

/-- Add direct contributions and ambient light before exposure. -/
def illumination (lights : List Spotlight) (ambient : Rat) (walls : List Box3) (p : Vector3) :=
  ambient + sumBy (fun l => l.sample walls p) lights

end Spotlight

/-- Lens and camera coordinates use one length unit. Positive Z points forward.
The aperture is a diameter, and focus must lie beyond the focal length. -/
structure RenderLens where
  focal : Rat
  aperture : Rat
  focus : Rat
  near : Rat
  far : Rat
  exposure : Rat := 1
  valid : 0 < focal ∧ 0 ≤ aperture ∧ focal < focus ∧ 0 < near ∧ near ≤ far ∧ 0 ≤ exposure :=
    by decide +kernel
  deriving Repr, DecidableEq

namespace RenderLens
variable (lens : RenderLens)

/-- Project to a virtual image plane at the focal length, with no lateral
crop. Clip only by the inclusive near and far depths. -/
def project? (p : Vector3) : Option (Rat × Rat) :=
  if lens.near ≤ p.z ∧ p.z ≤ lens.far then
    some (p.x*lens.focal/p.z,p.y*lens.focal/p.z)
  else none

theorem project?_iff (p : Vector3) :
    (lens.project? p).isSome ↔ lens.near ≤ p.z ∧ p.z ≤ lens.far := by
  unfold project?
  split <;> simp_all

/-- Thin-lens circle of confusion diameter at the focused sensor plane.
Reject nonpositive subject depths. A pinhole has zero blur. -/
def blur? (depth : Rat) : Option Rat :=
  if 0 < depth then
    some (lens.aperture*lens.focal * max (depth-lens.focus) (lens.focus-depth) /
      (depth*(lens.focus-lens.focal)))
  else none

theorem focus_sharp : lens.blur? lens.focus = some 0 := by
  have pos : 0 < lens.focus := by have := lens.valid; grind
  simp [blur?,pos,Rat.sub_self,Rat.div_def,Rat.max_def]

/-- Clamp a linear channel after exposure, before display encoding. -/
def expose (level : Rat) := min 1 (max 0 (lens.exposure*level))

theorem expose_bounds (level : Rat) : 0 ≤ lens.expose level ∧ lens.expose level ≤ 1 := by
  simp only [expose,Rat.min_def,Rat.max_def]
  grind

end RenderLens
end Gamelib
