import GamelibProofs.Exponential
import Gamelib.Physics.Drag.Auto

/-!
# Exponential damping over the reals

The upper endpoints converge to the exponential. Interval refinement keeps
all later endpoints in each closed interval, so the limit belongs to it too.
-/

namespace Gamelib.Motion

open GamelibProofs

/-- The exact exponential multiplier belongs to every computed interval. -/
theorem dragBounds_real {x lo hi : ℚ} {n : ℕ} (h : dragBounds x n = some (lo,hi)) :
    (lo : ℝ) ≤ Real.exp (-(x : ℝ)) ∧ Real.exp (-(x : ℝ)) ≤ (hi : ℝ) := by
  have hx : 0 ≤ x := by
    by_contra neg
    simp [dragBounds, guard, neg, failure] at h
  let k := max 1 x.ceil.toNat
  have hk : 0 < k := by unfold k; omega
  let y := x / k
  -- Later upper endpoints stay inside the original closed interval.
  have lim := reciprocal_limit x k hk
  apply isClosed_Icc.mem_of_tendsto lim
  filter_upwards [Filter.eventually_ge_atTop n] with i le
  obtain ⟨a,b,eq⟩ := dragBounds_exists i hx
  have upper : b = (1 / (expSeriesState y i).2)^k := by
    unfold dragBounds at eq
    rw [show guard (0 ≤ x) = (some () : Option Unit) by simp [guard, hx]] at eq
    exact (Prod.mk.inj (Option.some.inj eq)).2.symm
  obtain ⟨left,right⟩ := dragBounds_refines le h eq
  have lower := left.trans (dragBounds_spec eq).2.1
  rw [← upper]
  exact ⟨Rat.cast_le.mpr lower, Rat.cast_le.mpr right⟩

/-- For an accepted fixed order, the absolute velocity error is at most the
input speed times the multiplier tolerance. -/
theorem damp_error_real {v r t tol out : ℚ} {n : ℕ} (h : damp v r t tol n = some out) :
    |(out : ℝ) - v * Real.exp (-(r * t : ℝ))| ≤ |(v : ℝ)| * tol := by
  have valid : (r ≥ 0 && t ≥ 0 && tol ≥ 0) = true := by
    by_contra bad
    simp only [damp, guard, ite_eq_right bad, failure] at h
    contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨hr, ht⟩, htolerance⟩ := valid
  by_cases zero : r = 0 ∨ t = 0
  · have same : damp v r t tol n = some v := by
      rcases zero with rfl | rfl
      · exact damp_zero_rate _ _ _ _ ht htolerance
      · exact damp_zero _ _ _ _ hr htolerance
    have nonneg : 0 ≤ (tol : ℝ) := by exact_mod_cast htolerance
    rw [Option.some.inj (h.symm.trans same)]
    rcases zero with rfl | rfl <;> simpa using mul_nonneg (abs_nonneg (v : ℝ)) nonneg
  obtain ⟨nr, nt⟩ := not_or.mp zero
  obtain ⟨lo, hi, bounds⟩ := dragBounds_exists n (mul_nonneg hr ht)
  obtain ⟨_, _, _, width, rfl⟩ := (damp_iff _ _ _ _ _ _ _ _ nr nt bounds).mp h
  obtain ⟨lower, upper⟩ := dragBounds_real bounds
  have gap : (hi : ℝ) - lo ≤ 2 * tol := by exact_mod_cast width
  push_cast at lower upper ⊢
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

/-- Automatic order selection satisfies the same real error bound. -/
theorem dampAuto_error_real {v r t tol out : ℚ} {n : ℕ} (h : dampAuto v r t tol = some (n,out)) :
    |(out : ℝ) - v * Real.exp (-(r * t : ℝ))| ≤ |(v : ℝ)| * tol :=
  damp_error_real (dampAuto_first h).1

end Gamelib.Motion
