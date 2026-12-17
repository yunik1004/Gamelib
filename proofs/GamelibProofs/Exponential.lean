module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Convergence of the reciprocal Taylor sums used for exponential damping. -/

namespace GamelibProofs

/-- The last term and sum of the exponential series through the given order. -/
@[expose] public def expSeriesState (y : Rat) (order : Nat) : Rat × Rat :=
  order.fold (fun i _ state =>
    let term := state.1 * y / (i+1 : Nat)
    (term, state.2 + term)) (1, 1)

private theorem series_formula (y : ℚ) (n : ℕ) :
    (expSeriesState y n).1 = y^n / n.factorial ∧
    (expSeriesState y n).2 = ∑ i ∈ Finset.range (n+1), y^i / i.factorial := by
  induction n with
  | zero => simp [expSeriesState]
  | succ n ih =>
    have step : (expSeriesState y (n+1)).1 = (expSeriesState y n).1 * y / (n+1 : ℕ) ∧
        (expSeriesState y (n+1)).2 = (expSeriesState y n).2 + (expSeriesState y (n+1)).1 := by
      simp only [expSeriesState, Nat.fold_succ, and_self]
    have term : (expSeriesState y (n+1)).1 = y^(n+1) / (n+1).factorial := by
      rw [step.1, ih.1, Nat.factorial_succ, Nat.cast_mul, pow_succ,
        div_mul_eq_mul_div, div_div, mul_comm (n.factorial : ℚ)]
    exact ⟨term, by rw [step.2, ih.2, Finset.sum_range_succ _ (n+1), term]⟩

private theorem sum_limit (y : ℚ) : Filter.Tendsto (fun n : ℕ => ((expSeriesState y n).2 : ℝ))
    Filter.atTop (nhds (Real.exp (y : ℝ))) := by
  apply Filter.tendsto_ofReal_iff.mp
  rw [Complex.ofReal_exp, Complex.exp_def]
  let z : ℂ := ((y : ℝ) : ℂ)
  have lim : Filter.Tendsto (Complex.exp' z) Filter.atTop (nhds (Complex.exp' z).lim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    simp only [dist_eq_norm]
    exact CauSeq.equiv_lim (Complex.exp' z) ε hε
  refine (lim.comp (Filter.tendsto_add_atTop_nat 1)).congr' (Filter.Eventually.of_forall ?_)
  intro n
  dsimp only [Function.comp_apply]
  rw [(series_formula y n).2]
  simp [z, Complex.exp']

private theorem scale_limit (x : ℚ) (k : ℕ) (hk : 0 < k) (s : ℕ → ℚ)
    (hs : Filter.Tendsto (fun n => (s n : ℝ)) Filter.atTop
      (nhds (Real.exp ((x / (k : ℚ) : ℚ) : ℝ)))) :
    Filter.Tendsto (fun n => (((1 / s n)^k : ℚ) : ℝ)) Filter.atTop
      (nhds (Real.exp (-(x : ℝ)))) := by
  have kn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have lim := (hs.pow k).inv₀ (pow_ne_zero k (Real.exp_ne_zero _))
  rw [← Real.exp_nat_mul, Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ kn] at lim
  simpa only [one_div, Rat.cast_pow, Rat.cast_inv, inv_pow, Real.exp_neg] using lim

/-- Approximate exp(-x) by splitting x into k equal pieces and taking the
k-th power of the reciprocal Taylor sum. -/
public theorem reciprocal_limit (x : ℚ) (k : ℕ) (hk : 0 < k) :
    Filter.Tendsto (fun n => (((1 / (expSeriesState (x / k) n).2)^k : ℚ) : ℝ))
      Filter.atTop (nhds (Real.exp (-(x : ℝ)))) :=
  scale_limit x k hk _ (sum_limit _)

end GamelibProofs
