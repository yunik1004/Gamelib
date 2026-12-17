module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Contrast ratios and linear-light compositing over the reals. -/

namespace Gamelib.SRGB

/-- Contrast ratio of two relative luminances, in either order. -/
public noncomputable def ratioReal (x y : ℝ) : ℝ :=
  (max x y + 1/20) / (min x y + 1/20)

/-- Linear-light luminance after compositing ink x at opacity a over scene y. -/
public noncomputable def blendReal (x a y : ℝ) : ℝ := a * x + (1-a) * y

public theorem ratioReal_ge {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r ≤ ratioReal x y ↔ r * (y + 1/20) ≤ x + 1/20 ∨ r * (x + 1/20) ≤ y + 1/20 := by
  have d : 0 < min x y + 1/20 := by positivity
  rw [ratioReal, le_div_iff₀ d]
  have swap {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (p : r * (b + 1/20) ≤ a + 1/20) :
      r * (a + 1/20) ≤ b + 1/20 := by
    have le := add_le_add_left h (1/20)
    rcases le_total 0 r with pos | neg
    · exact (mul_le_mul_of_nonneg_left le pos).trans (p.trans le)
    · exact (mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans
        ((show 0 ≤ a + 1/20 by positivity).trans le)
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact ⟨Or.inr, fun p => p.elim (swap hx h) id⟩
  · rw [max_eq_left h, min_eq_right h]
    exact ⟨Or.inl, fun p => p.elim id (swap hy h)⟩

public theorem ratioReal_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 1 ≤ ratioReal x y := by
  rw [ratioReal_ge hx hy, one_mul, one_mul]
  exact le_total _ _

/-- The lowest contrast of fixed ink across a linear-light background transition. -/
public noncomputable def worstRatioReal (x a b : ℝ) :=
  ratioReal x (max (min a b) (min x (max a b)))

/-- Clamping the ink luminance to the background range attains the minimum ratio. -/
public theorem worstRatioReal_min (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast (ratioReal x '' Set.Icc (min a b) (max a b)) (worstRatioReal x a b) := by
  have ordered : min a b ≤ max a b := min_le_max
  refine ⟨⟨_, ⟨le_max_left _ _, max_le ordered (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, ⟨lo, hi⟩, rfl⟩
  have hy : 0 ≤ y := (le_min ha hb).trans lo
  unfold worstRatioReal
  rcases le_total x (min a b) with left | left
  · rw [min_eq_left (left.trans ordered), max_eq_left left, ratioReal, ratioReal,
      max_eq_right left, min_eq_left left, max_eq_right (left.trans lo), min_eq_left (left.trans lo)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rcases le_total (max a b) x with right | right
  · rw [min_eq_right right, max_eq_right ordered, ratioReal, ratioReal,
      max_eq_left right, min_eq_right right, max_eq_left (hi.trans right), min_eq_right (hi.trans right)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [min_eq_left right, max_eq_right left]
  have same : ratioReal x x = 1 := by
    simp only [ratioReal, max_self, min_self]
    exact div_self (by positivity)
  rw [same]
  exact ratioReal_one hx hy

end Gamelib.SRGB
