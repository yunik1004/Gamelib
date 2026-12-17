import GamelibProofs.Contrast
import Gamelib.Interaction.SRGB

/-! Relate byte decoding and definite contrast verdicts to real linear-light values. -/

namespace Gamelib.SRGB

/-- Decode one sRGB byte to linear light with the exact exponent 12/5. -/
noncomputable def channelReal (v : UInt8) : ℝ :=
  if encoded v ≤ 4045/100000 then (encoded v : ℝ) / (1292/100)
  else (base v : ℝ) ^ (12/5 : ℝ)

/-- Every iteration count encloses the exact linear channel. -/
theorem channel_real (v : UInt8) (n : Nat) :
    ((channel v n).low : ℝ) ≤ channelReal v ∧ channelReal v ≤ ((channel v n).high : ℝ) := by
  have spec := (channel_spec v n).2.2
  unfold channelReal
  split
  · rename_i linear
    rw [ite_eq_left linear] at spec
    rw [spec.2, spec.1]
    push_cast
    exact ⟨le_rfl, le_rfl⟩
  · rename_i nonlinear
    rw [ite_eq_right nonlinear] at spec
    have pos : 0 ≤ (base v : ℝ) := by
      apply Rat.cast_nonneg.mpr
      unfold base encoded
      positivity
    have pow5 : ((base v : ℝ) ^ (12/5 : ℝ)) ^ 5 = (base v : ℝ) ^ 12 := by
      rw [← Real.rpow_mul_natCast pos]
      norm_num
    have odd : Odd 5 := ⟨2, rfl⟩
    rw [← odd.pow_le_pow, ← odd.pow_le_pow (a := (base v : ℝ) ^ (12/5 : ℝ)), pow5]
    exact_mod_cast spec

/-- Relative luminance with exact linear-light channel values. -/
noncomputable def luminanceReal (c : RGB) : ℝ :=
  2126/10000 * channelReal c.red + 7152/10000 * channelReal c.green +
    722/10000 * channelReal c.blue

/-- The rational luminance interval contains the real weighted sum. -/
theorem luminance_real (c : RGB) (n : Nat) :
    ((luminance c n).low : ℝ) ≤ luminanceReal c ∧ luminanceReal c ≤ ((luminance c n).high : ℝ) := by
  have r := channel_real c.red n
  have g := channel_real c.green n
  have b := channel_real c.blue n
  simp only [luminance, RGB.weighted, luminanceReal]
  push_cast
  constructor <;> linarith

theorem luminanceReal_nonneg (c : RGB) : 0 ≤ luminanceReal c :=
  le_trans (Rat.cast_nonneg.mpr (luminance_valid c 0).1) (luminance_real c 0).1

private def inkLightQ (a r x y : ℚ) : Bool :=
  r * (y + 1/20) ≤ Contrast.blend x a y + 1/20

private def inkDarkQ (a r x y : ℚ) : Bool :=
  r * (Contrast.blend x a y + 1/20) ≤ y + 1/20

private def inkVerdict (ink scene : Bounds) (a r : ℚ) : Verdict :=
  if a < 0 ∨ 1 < a ∨ r < 1 then .invalid
  else if r == 1 || inkLightQ a r ink.low scene.high || inkDarkQ a r ink.high scene.low then .pass
  else if inkLightQ a r ink.high scene.low || inkDarkQ a r ink.low scene.high then .uncertain
  else .fail

private theorem inkLightQ_iff (a r x y : ℚ) :
    inkLightQ a r x y ↔ (r : ℝ) * (y + 1/20) ≤ blendReal x a y + 1/20 := by
  unfold inkLightQ Contrast.blend blendReal
  rw [decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

private theorem inkDarkQ_iff (a r x y : ℚ) :
    inkDarkQ a r x y ↔ (r : ℝ) * (blendReal x a y + 1/20) ≤ y + 1/20 := by
  unfold inkDarkQ Contrast.blend blendReal
  rw [decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

private theorem inkLight_mono {a r x y u v : ℝ} (alpha : 0 ≤ a) (threshold : 1 ≤ r)
    (ink : x ≤ u) (scene : v ≤ y) (pass : r * (y + 1/20) ≤ blendReal x a y + 1/20) :
    r * (v + 1/20) ≤ blendReal u a v + 1/20 := by
  unfold blendReal at *
  linarith [mul_nonneg alpha (sub_nonneg.mpr ink),
    mul_nonneg (show 0 ≤ r - 1 + a by linarith) (sub_nonneg.mpr scene)]

private theorem inkDark_mono {a r x y u v : ℝ} (alpha : 0 ≤ a) (threshold : 1 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ink : u ≤ x) (scene : y ≤ v)
    (pass : r * (blendReal x a y + 1/20) ≤ y + 1/20) :
    r * (blendReal u a v + 1/20) ≤ v + 1/20 := by
  unfold blendReal at *
  have pos : 0 ≤ r * a := mul_nonneg (by linarith) alpha
  have slope : 0 ≤ 1 - r * (1 - a) := by
    apply le_of_not_gt
    intro bad
    have := mul_pos (show 0 < r * (1 - a) - 1 by linarith) (show 0 < y + 1/20 by linarith)
    linarith [mul_nonneg pos hx]
  linarith [mul_nonneg pos (sub_nonneg.mpr ink), mul_nonneg slope (sub_nonneg.mpr scene)]

/-- A definite verdict compares the composite with the same scene used in the blend. -/
theorem inkContrast_real (ink scene : RGB) (a r : ℚ) (iterations : ℕ) :
    match inkContrast ink scene a r iterations with
    | .pass => (r : ℝ) ≤ ratioReal (blendReal (luminanceReal ink) a (luminanceReal scene))
        (luminanceReal scene)
    | .fail => ratioReal (blendReal (luminanceReal ink) a (luminanceReal scene))
        (luminanceReal scene) < r
    | .uncertain => 1 < r
    | .invalid => a < 0 ∨ 1 < a ∨ r < 1 := by
  let i := luminance ink iterations
  let b := luminance scene iterations
  rw [show inkContrast ink scene a r iterations = inkVerdict i b a r from rfl]
  unfold inkVerdict
  by_cases bad : a < 0 ∨ 1 < a ∨ r < 1
  · rw [ite_eq_left bad]; exact bad
  rw [ite_eq_right bad]
  have alpha : 0 ≤ (a : ℝ) := by exact_mod_cast (show 0 ≤ a by grind)
  have maxAlpha : (a : ℝ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by grind)
  have threshold : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by grind)
  have hx := luminance_real ink iterations
  have hy := luminance_real scene iterations
  have nx := luminanceReal_nonneg ink
  have ny := luminanceReal_nonneg scene
  have sy : 0 ≤ (b.low : ℝ) := by exact_mod_cast (luminance_valid scene iterations).1
  have nb : 0 ≤ blendReal (luminanceReal ink) a (luminanceReal scene) :=
    add_nonneg (mul_nonneg alpha nx) (mul_nonneg (sub_nonneg.mpr maxAlpha) ny)
  by_cases ok : (r == 1 || inkLightQ a r i.low b.high || inkDarkQ a r i.high b.low)
  · rw [ite_eq_left ok]
    simp only [Bool.or_eq_true, beq_iff_eq, inkLightQ_iff, inkDarkQ_iff] at ok
    rcases ok with (rfl | light) | dark
    · simpa using ratioReal_one nb ny
    · exact (ratioReal_ge nb ny).mpr (.inl (inkLight_mono alpha threshold hx.1 hy.2 light))
    · exact (ratioReal_ge nb ny).mpr (.inr
        (inkDark_mono alpha threshold (nx.trans hx.2) sy hx.2 hy.1 dark))
  rw [ite_eq_right ok]
  simp only [Bool.or_eq_true, beq_iff_eq] at ok
  by_cases possible : (inkLightQ a r i.high b.low || inkDarkQ a r i.low b.high)
  · rw [ite_eq_left possible]; grind
  rw [ite_eq_right possible]
  apply lt_of_not_ge
  intro pass
  apply possible
  rw [Bool.or_eq_true, inkLightQ_iff, inkDarkQ_iff]
  exact ((ratioReal_ge nb ny).mp pass).imp (inkLight_mono alpha threshold hx.2 hy.1)
    (inkDark_mono alpha threshold nx ny hx.1 hy.2)

/-- Opaque colors use the exact contrast ratio with no rounding at the threshold. -/
theorem contrast_real (a b : RGB) (minimum : ℚ) (iterations : ℕ) :
    match contrast a b minimum iterations with
    | .pass => (minimum : ℝ) ≤ ratioReal (luminanceReal a) (luminanceReal b)
    | .fail => ratioReal (luminanceReal a) (luminanceReal b) < minimum
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 := by
  have h := inkContrast_real a b 1 minimum iterations
  rw [inkContrast_opaque] at h
  cases e : contrast a b minimum iterations <;> simp [e, blendReal, show ¬(1 : ℚ) < 0 by decide] at h ⊢ <;> exact h

private def rampEnough (r x y : ℚ) : Bool :=
  r * (y + 1/20) ≤ x + 1/20

private theorem rampEnough_cast (r x y : ℚ) :
    rampEnough r x y ↔ (r : ℝ) * (y + 1/20) ≤ x + 1/20 := by
  simp only [rampEnough, decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

private theorem ramp_mono {r x y u v : ℝ} (hr : 0 ≤ r) (hx : x ≤ u) (hy : v ≤ y)
    (ok : r * (y + 1/20) ≤ x + 1/20) : r * (v + 1/20) ≤ u + 1/20 :=
  (mul_le_mul_of_nonneg_left (add_le_add_left hy _) hr).trans (ok.trans (add_le_add_left hx _))

private def rampVerdict (x a b : Bounds) (r : ℚ) : Verdict :=
  if r < 1 then .invalid
  else if r == 1 ||
    (rampEnough r x.low a.high && rampEnough r x.low b.high) ||
    (rampEnough r a.low x.high && rampEnough r b.low x.high) then .pass
  else if (rampEnough r x.high a.low && rampEnough r x.high b.low) ||
    (rampEnough r a.high x.low && rampEnough r b.high x.low) then .uncertain
  else .fail

/-- A passing transition meets the minimum at every intermediate luminance.
A failure gives a luminance in the closed interval that misses the minimum. -/
theorem rampContrast_real (ink start stop : RGB) (minimum : ℚ) (iterations : ℕ) :
    match rampContrast ink start stop minimum iterations with
    | .pass => ∀ y : ℝ, min (luminanceReal start) (luminanceReal stop) ≤ y →
        y ≤ max (luminanceReal start) (luminanceReal stop) →
        (minimum : ℝ) ≤ ratioReal (luminanceReal ink) y
    | .fail => ∃ y : ℝ, min (luminanceReal start) (luminanceReal stop) ≤ y ∧
        y ≤ max (luminanceReal start) (luminanceReal stop) ∧
        ratioReal (luminanceReal ink) y < (minimum : ℝ)
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 := by
  let i := luminance ink iterations
  let s := luminance start iterations
  let t := luminance stop iterations
  let x := luminanceReal ink
  let a := luminanceReal start
  let b := luminanceReal stop
  have ix := luminance_real ink iterations
  have sa := luminance_real start iterations
  have tb := luminance_real stop iterations
  have nx := luminanceReal_nonneg ink
  have small := le_min (luminanceReal_nonneg start) (luminanceReal_nonneg stop)
  rw [show rampContrast ink start stop minimum iterations = rampVerdict i s t minimum from rfl]
  unfold rampVerdict
  split_ifs with invalid ok maybe
  · exact invalid
  · intro y lo hi
    have pos : (0 : ℝ) ≤ minimum := by exact_mod_cast (show 0 ≤ minimum by grind)
    have ny := small.trans lo
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, rampEnough_cast] at ok
    rcases ok with (rfl | light) | dark
    · simpa only [Rat.cast_one] using ratioReal_one nx ny
    · apply (ratioReal_ge nx ny).mpr
      rcases le_max_iff.mp hi with le | le
      · exact .inl (ramp_mono pos ix.1 (le.trans sa.2) light.1)
      · exact .inl (ramp_mono pos ix.1 (le.trans tb.2) light.2)
    · apply (ratioReal_ge nx ny).mpr
      rcases min_le_iff.mp lo with le | le
      · exact .inr (ramp_mono pos (sa.1.trans le) ix.2 dark.1)
      · exact .inr (ramp_mono pos (tb.1.trans le) ix.2 dark.2)
  · simp only [Bool.or_eq_true, beq_iff_eq] at ok
    grind
  · have pos : (0 : ℝ) ≤ minimum := by exact_mod_cast (show 0 ≤ minimum by grind)
    have gt : 1 < minimum := by
      simp only [Bool.or_eq_true, beq_iff_eq] at ok
      grind
    simp only [Bool.or_eq_true, Bool.and_eq_true, rampEnough_cast] at maybe
    by_contra noFailure
    have all (y : ℝ) (lo : min a b ≤ y) (hi : y ≤ max a b) :
        (minimum : ℝ) * (min x y + 1/20) ≤ max x y + 1/20 := by
      have denom : 0 < min x y + 1/20 :=
        add_pos_of_nonneg_of_pos (le_min nx (small.trans lo)) (by norm_num)
      apply (le_div_iff₀ denom).mp
      exact le_of_not_gt fun bad => noFailure ⟨y, lo, hi, bad⟩
    apply maybe
    by_cases left : max a b ≤ x
    · have h := all _ (min_le_max) le_rfl
      rw [min_eq_right left, max_eq_left left] at h
      exact .inl ⟨ramp_mono pos ix.2 (sa.1.trans (le_max_left _ _)) h,
        ramp_mono pos ix.2 (tb.1.trans (le_max_right _ _)) h⟩
    by_cases right : x ≤ min a b
    · have h := all _ le_rfl (min_le_max)
      rw [min_eq_left right, max_eq_right right] at h
      exact .inr ⟨ramp_mono pos ((min_le_left _ _).trans sa.2) ix.1 h,
        ramp_mono pos ((min_le_right _ _).trans tb.2) ix.1 h⟩
    have h := all x (le_of_not_ge right) (le_of_not_ge left)
    rw [min_self, max_self] at h
    have strict : (1 : ℝ) < minimum := by exact_mod_cast gt
    exact ((lt_mul_of_one_lt_left (show 0 < x + 1/20 from
      add_pos_of_nonneg_of_pos nx (by norm_num)) strict).not_ge h).elim

/-! ## Uncertainty at a finite precision -/

private theorem close (c : RGB) (n : ℕ) :
    luminanceReal c - 1 / 2^n ≤ ((luminance c n).low : ℝ) ∧
    ((luminance c n).high : ℝ) ≤ luminanceReal c + 1 / 2^n := by
  have width : ((luminance c n).high : ℝ) - (luminance c n).low ≤ 1 / 2^n := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast luminance_width c n
  have h := luminance_real c n
  constructor <;> linarith

-- Both luminances may vary by w. Cross multiplication costs at most
-- (1+r)*w, and the denominator is at least 1/20.
private theorem ratio_band {x y r w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) (hw : 0 ≤ w)
    (a : x + 1/20 ≤ r * (y + 1/20) + (1+r)*w)
    (b : y + 1/20 ≤ r * (x + 1/20) + (1+r)*w)
    (c : r * (y + 1/20) ≤ x + 1/20 + (1+r)*w ∨ r * (x + 1/20) ≤ y + 1/20 + (1+r)*w) :
    |ratioReal x y - r| ≤ 20 * (1+r)*w := by
  have rp : 0 ≤ r := by linarith
  have den : 0 < min x y + 1/20 := by positivity
  have err := mul_nonneg (mul_nonneg (show 0 ≤ 20 * (1+r) by positivity) hw) (le_min hx hy)
  have lower : r * (min x y + 1/20) ≤ max x y + 1/20 + (1+r)*w := by
    rcases c with h | h
    · exact (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_right _ _) _) rp).trans
        (h.trans (by linarith [le_max_left x y]))
    · exact (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_left _ _) _) rp).trans
        (h.trans (by linarith [le_max_right x y]))
  have upper : max x y + 1/20 ≤ r * (min x y + 1/20) + (1+r)*w := by
    rcases le_total x y with h | h
    · rwa [max_eq_right h, min_eq_left h]
    · rwa [max_eq_left h, min_eq_right h]
  rw [ratioReal, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ den, div_le_iff₀ den]
  constructor <;> linarith

private theorem blend_shift {x y u v a w : ℝ}
    (alpha : 0 ≤ a) (opaqueBound : a ≤ 1) (hx : x ≤ u + w) (hy : y ≤ v + w) :
    blendReal x a y ≤ blendReal u a v + w := by
  unfold blendReal
  linarith only [mul_le_mul_of_nonneg_left hx alpha,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr opaqueBound)]

/-- For an uncertain blend, the true contrast lies within the reported
uncertainty bound of the threshold. -/
theorem inkContrast_uncertain {ink scene : RGB} {a r : ℚ} {n : ℕ}
    (h : inkContrast ink scene a r n = .uncertain) :
    |ratioReal (blendReal (luminanceReal ink) a (luminanceReal scene)) (luminanceReal scene) -
      (r : ℝ)| ≤ 20 * (1 + (r : ℝ)) * (1 / 2^n) := by
  let i := luminance ink n
  let b := luminance scene n
  change inkVerdict i b a r = .uncertain at h
  unfold inkVerdict at h
  split at h
  · contradiction
  rename_i valid
  split at h
  · contradiction
  rename_i missed
  split at h
  · rename_i possible
    have alpha : 0 ≤ (a : ℝ) := by exact_mod_cast (show 0 ≤ a by grind)
    have maxAlpha : (a : ℝ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by grind)
    have threshold : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by grind)
    have hr : 0 ≤ (r : ℝ) := zero_le_one.trans threshold
    have ny := luminanceReal_nonneg scene
    have nb : 0 ≤ blendReal (luminanceReal ink) a (luminanceReal scene) :=
      add_nonneg (mul_nonneg alpha (luminanceReal_nonneg ink))
        (mul_nonneg (sub_nonneg.mpr maxAlpha) ny)
    simp only [Bool.or_eq_true, inkLightQ_iff, inkDarkQ_iff, not_or, not_le] at missed possible
    have ci := close ink n
    have cb := close scene n
    have hy := luminance_real scene n
    have w : (0 : ℝ) ≤ 1 / 2^n := by positivity
    have shiftUp := blend_shift alpha maxAlpha (sub_le_iff_le_add.mp ci.1)
      (hy.2.trans (le_add_of_nonneg_right w))
    have shiftDown := blend_shift alpha maxAlpha ci.2
      (hy.1.trans (le_add_of_nonneg_right w))
    apply ratio_band nb ny threshold w
    · linarith only [missed.1.2, shiftUp, mul_le_mul_of_nonneg_left cb.2 hr]
    · linarith only [missed.2, cb.1, mul_le_mul_of_nonneg_left shiftDown hr]
    · rcases possible with light | dark
      · left
        linarith only [light, shiftDown, mul_le_mul_of_nonneg_left cb.1 hr]
      · right
        linarith only [dark, cb.2, mul_le_mul_of_nonneg_left shiftUp hr]
  · contradiction


/-- An uncertain opaque comparison bounds the distance to the threshold. -/
theorem contrast_uncertain {ink scene : RGB} {r : ℚ} {n : ℕ}
    (h : contrast ink scene r n = .uncertain) :
    |ratioReal (luminanceReal ink) (luminanceReal scene) - (r : ℝ)| ≤
      20 * (1 + (r : ℝ)) * (1 / 2^n) := by
  rw [← inkContrast_opaque] at h
  simpa only [blendReal, Rat.cast_one, one_mul, sub_self, zero_mul, add_zero] using
    inkContrast_uncertain h

/-- For a transition, uncertainty bounds the distance between the threshold
and the minimum ratio over the entire closed range. -/
theorem rampContrast_uncertain {ink start stop : RGB} {r : ℚ} {n : ℕ}
    (h : rampContrast ink start stop r n = .uncertain) :
    |worstRatioReal (luminanceReal ink) (luminanceReal start) (luminanceReal stop) - (r : ℝ)| ≤
      20 * (1 + (r : ℝ)) * (1 / 2^n) := by
  let x := luminanceReal ink
  let a := luminanceReal start
  let b := luminanceReal stop
  let y := max (min a b) (min x (max a b))
  let w : ℝ := 1 / 2^n
  have lo : min a b ≤ y := le_max_left _ _
  have hi : y ≤ max a b := max_le min_le_max (min_le_right _ _)
  have nx : 0 ≤ x := luminanceReal_nonneg ink
  have ny := (le_min (luminanceReal_nonneg start) (luminanceReal_nonneg stop)).trans lo
  have nw : 0 ≤ w := by unfold w; positivity
  change rampVerdict (luminance ink n) (luminance start n) (luminance stop n) r = _ at h
  unfold rampVerdict at h
  split_ifs at h with bad sure maybe
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast le_of_not_gt bad
  have pos : (0 : ℝ) ≤ r := zero_le_one.trans hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, rampEnough_cast] at sure maybe
  have ordered {u v : ℝ} (nv : 0 ≤ v) (uv : u ≤ v) :
      u + 1/20 ≤ r * (v + 1/20) + (1+(r : ℝ))*w := by
    have p := mul_le_mul_of_nonneg_right hr (show 0 ≤ v + 1/20 by positivity)
    linarith only [p, uv, show 0 ≤ (1+(r : ℝ))*w by positivity]
  have reject {u v p q : ℝ} (hp : u - w ≤ p) (hq : q ≤ v + w)
      (fail : ¬ u + 1/20 ≤ r * (v + 1/20) + (1+(r : ℝ))*w) :
      (r : ℝ) * (q + 1/20) ≤ p + 1/20 := by
    linarith only [hp, mul_le_mul_of_nonneg_left hq pos, fail]
  have accept {u v p q : ℝ} (hp : p ≤ u + w) (hq : v - w ≤ q)
      (ok : (r : ℝ) * (q + 1/20) ≤ p + 1/20) :
      (r : ℝ) * (v + 1/20) ≤ u + 1/20 + (1+(r : ℝ))*w := by
    linarith only [hp, mul_le_mul_of_nonneg_left hq pos, ok]
  have ix := close ink n
  have sa := close start n
  have tb := close stop n
  apply ratio_band nx ny hr nw
  · by_cases le : x ≤ y
    · exact ordered ny le
    have hy : max a b ≤ y := (min_le_iff.mp (show min x (max a b) ≤ y from
      le_max_right _ _)).resolve_left le
    by_contra fail
    apply sure
    exact .inl (.inr ⟨reject ix.1 (sa.2.trans (add_le_add_left ((le_max_left _ _).trans hy) w)) fail,
      reject ix.1 (tb.2.trans (add_le_add_left ((le_max_right _ _).trans hy) w)) fail⟩)
  · by_cases le : y ≤ x
    · exact ordered nx le
    have hy : y ≤ min a b := (le_max_iff.mp (show y ≤ max (min a b) (min x (max a b)) from
      le_rfl)).resolve_right fun h => le (h.trans (min_le_left _ _))
    by_contra fail
    apply sure
    exact .inr ⟨reject ((sub_le_sub_right (hy.trans (min_le_left _ _)) w).trans sa.1) ix.2 fail,
      reject ((sub_le_sub_right (hy.trans (min_le_right _ _)) w).trans tb.1) ix.2 fail⟩
  · rcases maybe with light | dark
    · left
      rcases le_max_iff.mp hi with le | le
      · exact accept ix.2 ((sub_le_sub_right le w).trans sa.1) light.1
      · exact accept ix.2 ((sub_le_sub_right le w).trans tb.1) light.2
    · right
      rcases min_le_iff.mp lo with le | le
      · exact accept (sa.2.trans (add_le_add_left le w)) ix.1 dark.1
      · exact accept (tb.2.trans (add_le_add_left le w)) ix.1 dark.2

private theorem eventually_decided {f : ℕ → Verdict} {q r : ℝ} (hne : q ≠ r)
    (bound : ∀ n, f n = .uncertain → |q-r| ≤ 20 * (1+r) * (1 / 2^n)) :
    ∃ N, ∀ n ≥ N, f n ≠ .uncertain := by
  have lim : Filter.Tendsto (fun n : ℕ => 20 * (1+r) * (1 / 2^n)) Filter.atTop (nhds 0) := by
    have half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)
    simpa only [div_pow, one_pow, mul_zero] using half.const_mul (20 * (1+r))
  obtain ⟨N, small⟩ := Filter.eventually_atTop.mp
    (lim.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hne)))
  exact ⟨N, fun n hn h => (small n hn).not_ge (bound n h)⟩


/-- The computed rational bound equals the real error estimate. -/
theorem uncertaintyBound_real (r : ℚ) (n : ℕ) :
    (uncertaintyBound r n : ℝ) = 20 * (1 + (r : ℝ)) * (1 / 2^n) := by
  unfold uncertaintyBound
  push_cast
  rw [← mul_div_assoc, mul_one]

/-- At or above the selected precision, an uncertain result places the
actual ratio strictly inside the requested margin. -/
theorem iterationsFor_real {r margin : ℚ} {n m : ℕ} (h : iterationsFor r margin = some n)
    (le : n ≤ m) : 20 * (1 + (r : ℝ)) * (1 / 2^m) < (margin : ℝ) := by
  rw [← uncertaintyBound_real]
  exact Rat.cast_lt.mpr ((iterationsFor_spec h m).mp le)

/-- If the exact ratio differs from the threshold, sufficiently many bisections
rule out uncertainty. An invalid threshold still returns an invalid verdict. -/
theorem contrast_eventually (ink scene : RGB) (r : ℚ)
    (hne : ratioReal (luminanceReal ink) (luminanceReal scene) ≠ (r : ℝ)) :
    ∃ N, ∀ n ≥ N, contrast ink scene r n ≠ .uncertain :=
  eventually_decided hne (fun _ => contrast_uncertain)

/-- For valid inputs, the blend comparison resolves away from exact equality. -/
theorem inkContrast_eventually (ink scene : RGB) (a r : ℚ)
    (hne : ratioReal (blendReal (luminanceReal ink) a (luminanceReal scene))
      (luminanceReal scene) ≠ (r : ℝ)) :
    ∃ N, ∀ n ≥ N, inkContrast ink scene a r n ≠ .uncertain :=
  eventually_decided hne (fun _ => inkContrast_uncertain)

/-- A valid threshold different from the minimum transition ratio gives a definite verdict
at every sufficiently high precision. -/
theorem rampContrast_eventually (ink start stop : RGB) (r : ℚ)
    (hne : worstRatioReal (luminanceReal ink) (luminanceReal start) (luminanceReal stop) ≠ (r : ℝ)) :
    ∃ N, ∀ n ≥ N, rampContrast ink start stop r n ≠ .uncertain :=
  eventually_decided hne (fun _ => rampContrast_uncertain)

end Gamelib.SRGB
