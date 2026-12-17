import Gamelib.Presentation.Representation.Basic
import Gamelib.Space.Rigid

/-! Apply linear gain that falls with squared distance. -/

namespace Gamelib

/-- Radii in the same length unit as the source and listener coordinates. -/
structure DistanceGain where
  inner : Rat
  outer : Rat
  nonneg : 0 ≤ inner := by decide +kernel
  ordered : inner < outer := by decide +kernel
  deriving DecidableEq, Repr

namespace DistanceGain

/-- Validate radii supplied at runtime. -/
def check (inner outer : Rat) : Option DistanceGain :=
  if h : 0 ≤ inner ∧ inner < outer then some ⟨inner,outer,h.1,h.2⟩ else none

theorem check_iff (inner outer : Rat) :
    (check inner outer).isSome ↔ 0 ≤ inner ∧ inner < outer := by
  unfold check
  split <;> simp_all

variable (g : DistanceGain)

private theorem width : 0 < g.outer*g.outer - g.inner*g.inner := by
  have := g.ordered
  have := g.nonneg
  have := Rat.mul_pos (show 0 < g.outer-g.inner by grind)
    (show 0 < g.outer+g.inner by grind)
  grind

/-- Full gain through the inner radius and silence at and beyond the outer radius. -/
def atSq (d : Rat) : Rat :=
  max 0 (min 1 ((g.outer*g.outer-d)/(g.outer*g.outer-g.inner*g.inner)))

theorem bounds (d : Rat) : 0 ≤ g.atSq d ∧ g.atSq d ≤ 1 := by
  simp only [atSq,Rat.max_def,Rat.min_def]
  grind

/-- Convert a positive gain requirement up to one into a squared-distance bound. -/
theorem threshold_iff (d level : Rat) (lo : 0 < level) (hi : level ≤ 1) :
    level ≤ g.atSq d ↔ d ≤ g.outer*g.outer-level*(g.outer*g.outer-g.inner*g.inner) := by
  have eq : level ≤ (g.outer*g.outer-d)/(g.outer*g.outer-g.inner*g.inner) ↔
      d ≤ g.outer*g.outer-level*(g.outer*g.outer-g.inner*g.inner) := by
    rw [← Rat.not_lt,Rat.div_lt_iff g.width]
    grind
  rw [← eq]
  simp only [atSq,Rat.max_def,Rat.min_def]
  grind

theorem full_iff (d : Rat) : g.atSq d = 1 ↔ d ≤ g.inner*g.inner := by
  have := g.threshold_iff d 1 (by decide) Rat.le_refl
  have := (g.bounds d).2
  grind

theorem silent_iff (d : Rat) : g.atSq d = 0 ↔ g.outer*g.outer ≤ d := by
  have eq : 0 < (g.outer*g.outer-d)/(g.outer*g.outer-g.inner*g.inner) ↔
      d < g.outer*g.outer := by
    rw [Rat.lt_div_iff g.width,Rat.zero_mul]
    grind
  simp only [atSq,Rat.max_def,Rat.min_def]
  grind

/-- At the outer radius the multiplier is already zero. -/
theorem positive_iff (d : Rat) : 0 < g.atSq d ↔ d < g.outer*g.outer := by
  have nonneg := (g.bounds d).1
  have silent := g.silent_iff d
  grind

theorem antitone {a b : Rat} (le : a ≤ b) : g.atSq b ≤ g.atSq a := by
  by_cases pos : 0 < g.atSq b
  · have rule := fun d => g.threshold_iff d (g.atSq b) pos (g.bounds b).2
    exact (rule a).mpr (Rat.le_trans le ((rule b).mp Rat.le_refl))
  exact Rat.le_trans (Rat.not_lt.mp pos) (g.bounds a).1

/-- Gain for two points expressed in the same coordinate system. -/
def between (source listener : Vector3) := g.atSq (source-listener).normSq

theorem between_rigid (r : Rigid3) (s l : Vector3) :
    g.between (r.point s) (r.point l) = g.between s l := by
  rw [between,between,Rigid3.distance]

end DistanceGain

/-- Apply distance gain without changing the clip or its bus. -/
def Audio.spatial {C B : Type} (sound : Audio C B Rat) (curve : DistanceGain)
    (source listener : Vector3) : Audio C B Rat :=
  {sound with gain := sound.gain * curve.between source listener}

theorem Audio.spatial_bounds {C B : Type} (sound : Audio C B Rat) (curve : DistanceGain)
    (source listener : Vector3) (nonneg : 0 ≤ sound.gain) :
    0 ≤ (sound.spatial curve source listener).gain ∧
      (sound.spatial curve source listener).gain ≤ sound.gain := by
  obtain ⟨lo,hi⟩ := curve.bounds (source-listener).normSq
  exact ⟨Rat.mul_nonneg nonneg lo,by
    simpa [spatial,DistanceGain.between] using Rat.mul_le_mul_of_nonneg_left hi nonneg⟩

end Gamelib
