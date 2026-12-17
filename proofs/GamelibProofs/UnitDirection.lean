import GamelibProofs.RealGeometry
import Gamelib.Space.UnitDirection

/-! Interpret exact direction components and signed angle tests over the reals. -/

namespace Gamelib.RootRatio

/-- Interpret the denominator using its positive real square root. -/
noncomputable def value (x : RootRatio) : ℝ :=
  (x.numerator : ℝ) / √(x.radicand : ℝ)

theorem value_sq (x : RootRatio) : x.value ^ 2 = (x.square : ℝ) := by
  have pos : 0 < (x.radicand : ℝ) := by exact_mod_cast x.positive
  rw [value,div_pow,Real.sq_sqrt pos.le,square,pow_two]
  push_cast
  rfl

theorem value_nonneg (x : RootRatio) : 0 ≤ x.value ↔ 0 ≤ x.numerator := by
  have pos : 0 < (x.radicand : ℝ) := by exact_mod_cast x.positive
  rw [value,le_div_iff₀ (Real.sqrt_pos.mpr pos),zero_mul]
  exact_mod_cast Iff.rfl

/-- The signed comparison agrees with the real threshold even for irrational components. -/
theorem atLeast_real (x : RootRatio) (threshold : ℚ) :
    x.atLeast threshold ↔ (threshold : ℝ) ≤ x.value := by
  have lo : threshold * threshold ≤ x.square ↔ (threshold : ℝ)^2 ≤ x.value^2 := by
    rw [value_sq,pow_two]
    exact_mod_cast Iff.rfl
  have hi : x.square ≤ threshold * threshold ↔ x.value^2 ≤ (threshold : ℝ)^2 := by
    rw [value_sq,pow_two]
    exact_mod_cast Iff.rfl
  have neg : threshold < 0 ↔ (threshold : ℝ) < 0 := by exact_mod_cast Iff.rfl
  unfold atLeast
  split
  · rename_i h
    have hx := x.value_nonneg.mpr h
    simp only [Bool.or_eq_true,decide_eq_true_eq,lo]
    rcases le_total threshold 0 with ht|ht
    · exact iff_of_true (.inl ht) (le_trans (by exact_mod_cast ht) hx)
    rw [sq_le_sq₀ (by exact_mod_cast ht) hx]
    exact or_iff_right_of_imp fun h => le_trans (by exact_mod_cast h) hx
  · rename_i h
    have hx := lt_of_not_ge (mt x.value_nonneg.mp h)
    simp only [Bool.and_eq_true,decide_eq_true_eq,neg,hi]
    have eq (ht : (threshold : ℝ) < 0) :
        x.value^2 ≤ (threshold : ℝ)^2 ↔ (threshold : ℝ) ≤ x.value := by
      simpa using sq_le_sq₀ (neg_nonneg.mpr hx.le) (neg_nonneg.mpr ht.le)
    exact ⟨fun ⟨ht,le⟩ => (eq ht).mp le,
      fun le => ⟨lt_of_le_of_lt le hx,(eq (lt_of_le_of_lt le hx)).mpr le⟩⟩

private theorem interval {lo hi : ℚ} {v : ℝ} (hv : 0 ≤ v) (hl : 0 ≤ lo) (le : lo ≤ hi)
    (lower : ((lo*lo : ℚ) : ℝ) ≤ v^2) (upper : v^2 ≤ ((hi*hi : ℚ) : ℝ)) :
    (lo : ℝ) ≤ v ∧ v ≤ (hi : ℝ) := by
  have hh := Rat.le_trans hl le
  rw [Rat.cast_mul,← pow_two,sq_le_sq₀ (by exact_mod_cast hl) hv] at lower
  rw [Rat.cast_mul,← pow_two,sq_le_sq₀ hv (by exact_mod_cast hh)] at upper
  exact ⟨lower,upper⟩

/-- Both signed endpoints enclose the real value within the requested width. -/
theorem bounds?_real {x : RootRatio} {precision : ℕ} {b : ℚ × ℚ}
    (h : x.bounds? precision = some b) :
    (b.1 : ℝ) ≤ x.value ∧ x.value ≤ (b.2 : ℝ) ∧
      (b.2 : ℝ) - b.1 ≤ 1 / (precision : ℝ) := by
  obtain ⟨le,width,eq⟩ := bounds?_spec h
  have hw : ((b.2 - b.1 : ℚ) : ℝ) ≤ ((1 / (precision : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr width
  push_cast at hw
  rw [← and_assoc]
  refine ⟨?_,hw⟩
  split at eq
  · rename_i sign
    apply interval (x.value_nonneg.mpr sign) eq.1 le
    · rw [value_sq]; exact Rat.cast_le.mpr eq.2.1
    · rw [value_sq]; exact Rat.cast_le.mpr eq.2.2
  · rename_i sign
    have hn := neg_nonneg.mpr (lt_of_not_ge (mt x.value_nonneg.mp sign)).le
    have bounds : ((-b.2 : ℚ) : ℝ) ≤ -x.value ∧ -x.value ≤ ((-b.1 : ℚ) : ℝ) := by
      apply interval hn (neg_nonneg.mpr eq.1) (neg_le_neg le)
      · rw [neg_mul_neg,neg_sq,value_sq]; exact Rat.cast_le.mpr eq.2.1
      · rw [neg_mul_neg,neg_sq,value_sq]; exact Rat.cast_le.mpr eq.2.2
    simpa [and_comm] using bounds

theorem toRat?_real {x : RootRatio} {v : ℚ} (h : x.toRat? = some v) :
    x.value = (v : ℝ) := by
  obtain ⟨sign,sq⟩ := toRat?_spec h
  have eq (t : ℚ) : (t : ℝ) ≤ x.value ↔ (t : ℝ) ≤ v := by
    rw [← atLeast_real,atLeast_iff x t v sign sq]
    exact_mod_cast Iff.rfl
  have same : x.value^2 = (v : ℝ)^2 := by rw [value_sq,← sq,Rat.cast_mul,← pow_two]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with e|e
  · exact e
  have lo := (eq v).mpr le_rfl
  have hi := (eq (-v)).mp (by simpa using e.ge)
  rw [Rat.cast_neg,← e] at hi
  exact le_antisymm hi lo

end Gamelib.RootRatio

/-- The real components form a unit vector even when no rational unit vector
points along the chosen axis. -/
theorem Gamelib.UnitDirection.components_norm_real (d : Gamelib.UnitDirection) :
    d.components.1.value^2 + d.components.2.1.value^2 + d.components.2.2.value^2 = 1 := by
  simp only [Gamelib.RootRatio.value_sq]
  exact_mod_cast d.components_norm

namespace Gamelib.UnitDirection
open Gamelib.RealGeometry

/-- Real coordinates in the same space as the joint solver. -/
noncomputable def toPoint (d : UnitDirection) : Point :=
  (d.components.1.value, d.components.2.1.value, d.components.2.2.value)

/-- The symbolic cosine evaluates to the real dot product of the normalized axes. -/
theorem cosine_real (a b : UnitDirection) :
    (a.cosine b).value = dotReal a.toPoint b.toPoint := by
  have ha : 0 ≤ (a.axis.normSq : ℝ) := by exact_mod_cast (Rat.le_of_lt a.positive)
  simp only [dotReal,toPoint,components,cosine,RootRatio.value,Rat.cast_add,Rat.cast_mul,
    Real.sqrt_mul ha,div_mul_div_comm,← add_div]

end Gamelib.UnitDirection
