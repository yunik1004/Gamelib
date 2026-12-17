import Gamelib.Interaction.SRGB.Channel
import Gamelib.Interaction.Contrast.Basic
import Gamelib.Presentation.RGB

/-! Bound relative luminance and check contrast for opaque, translucent and fading colors. -/

namespace Gamelib.SRGB

def luminance (color : RGB) (iterations : Nat := 24) : Bounds :=
  let r := channel color.red iterations
  let g := channel color.green iterations
  let b := channel color.blue iterations
  ⟨RGB.weighted r.low g.low b.low,RGB.weighted r.high g.high b.high⟩

theorem luminance_valid (color : RGB) (n : Nat) : (luminance color n).valid := by
  have r := (channel_spec color.red n).1
  have g := (channel_spec color.green n).1
  have b := (channel_spec color.blue n).1
  simp only [luminance,Bounds.valid,RGB.weighted] at *
  grind

theorem luminance_width (color : RGB) (n : Nat) :
    ((luminance color n).high - (luminance color n).low) * 2^n ≤ 1 := by
  have r := (channel_spec color.red n).2.1
  have g := (channel_spec color.green n).2.1
  have b := (channel_spec color.blue n).2.1
  simp only [luminance,RGB.weighted]
  grind

theorem luminance_contains (color : RGB) (n : Nat) {r g b : Rat}
    (hr : (channel color.red n).contains r) (hg : (channel color.green n).contains g)
    (hb : (channel color.blue n).contains b) :
    (luminance color n).contains (RGB.weighted r g b) := by
  simp only [luminance,Bounds.contains,RGB.weighted] at *
  grind

inductive Verdict where
  | pass | fail | uncertain | invalid
  deriving DecidableEq, Repr

/-- If a contrast check is uncertain, the exact ratio differs from the minimum
by at most this amount. For a ramp, use the lowest ratio over the transition. -/
def uncertaintyBound (minimum : Rat) (iterations : Nat := 24) : Rat :=
  20 * (1 + minimum) / 2^iterations

/-- Least iteration count whose uncertainty bound is strictly below the margin.
Reject a minimum below one or a nonpositive margin. A particular pair of colors
may give a definite answer at a lower precision. -/
def iterationsFor (minimum margin : Rat) : Option Nat := do
  guard (1 ≤ minimum ∧ 0 < margin)
  let k := (20 * (1 + minimum) / margin).floor.toNat
  return if k = 0 then 0 else k.log2 + 1

theorem iterationsFor_isSome (minimum margin : Rat) :
    (iterationsFor minimum margin).isSome ↔ 1 ≤ minimum ∧ 0 < margin := by
  simp [iterationsFor, guard]
  split <;> simp_all [failure]

/-- A count meets or exceeds the requested precision exactly when its bound
is below the margin. -/
theorem iterationsFor_spec {minimum margin : Rat} {n : Nat}
    (h : iterationsFor minimum margin = some n) (m : Nat) :
    n ≤ m ↔ uncertaintyBound minimum m < margin := by
  by_cases valid : 1 ≤ minimum ∧ 0 < margin
  · simp [iterationsFor, guard, valid, -Int.toNat_eq_zero] at h
    subst n
    let k := (20 * (1 + minimum) / margin).floor.toNat
    have pos : 0 < (2 : Rat)^m := Rat.pow_pos (by decide)
    have eq : uncertaintyBound minimum m < margin ↔ k < 2^m := by
      rw [uncertaintyBound, Rat.div_lt_iff pos, Rat.mul_comm margin,
        ← Rat.div_lt_iff valid.2]
      have cast : (2 : Rat)^m = ↑((↑(2^m : Nat) : Int)) := by
        rw [Rat.intCast_natCast, Rat.natCast_pow]
        rfl
      rw [cast, ← Rat.floor_lt_iff]
      have two : 0 < 2^m := Nat.pow_pos (by decide : 0 < 2)
      unfold k
      omega
    rw [eq]
    by_cases zero : k = 0
    · rw [ite_eq_left zero,zero]
      exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide : 0 < 2))
    · rw [ite_eq_right zero, ← Nat.log2_lt zero]
      exact Iff.rfl
  · simp [iterationsFor, guard, valid, failure] at h

private def enough (minimum light dark : Rat) : Bool :=
  minimum * (dark + 1/20) ≤ light + 1/20

/-- Both orientations are possible until the two luminance intervals separate. -/
def compareBounds (a b : Bounds) (minimum : Rat) : Verdict :=
  if minimum < 1 then .invalid
  else if minimum == 1 || enough minimum a.low b.high || enough minimum b.low a.high then .pass
  else if enough minimum a.high b.low || enough minimum b.high a.low then .uncertain
  else .fail

private theorem enough_mono {r x y u v : Rat} (pos : 1 ≤ r) (lighter : x ≤ u) (darker : v ≤ y)
    (ok : enough r x y) : enough r u v := by
  have := Rat.mul_le_mul_of_nonneg_left (c := r) (show v + 1/20 ≤ y + 1/20 by grind) (by grind)
  simp [enough] at *
  grind

private theorem either_way {x y r : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 1 ≤ r) :
    r ≤ Contrast.ratio x y ↔ enough r x y ∨ enough r y x := by
  simpa only [enough,decide_eq_true_eq] using Contrast.ratio_ge_either hx hy pos

theorem compareBounds_spec {a b : Bounds} {x y : Rat} (minimum : Rat)
    (vx : 0 ≤ x) (vy : 0 ≤ y) (hx : a.contains x) (hy : b.contains y) :
    match compareBounds a b minimum with
    | .pass => minimum ≤ Contrast.ratio x y
    | .fail => Contrast.ratio x y < minimum
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 := by
  unfold compareBounds
  by_cases invalid : minimum < 1
  · rw [ite_eq_left invalid]; exact invalid
  · rw [ite_eq_right invalid]
    have pos : 1 ≤ minimum := by grind
    have iff := either_way (x := x) (y := y) vx vy pos
    by_cases ok : (minimum == 1 || enough minimum a.low b.high || enough minimum b.low a.high)
    · rw [ite_eq_left ok]
      apply iff.mpr
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      rcases ok with (rfl | left) | right
      · simp [enough]; grind
      · exact .inl (enough_mono pos hx.1 hy.2 left)
      · exact .inr (enough_mono pos hy.1 hx.2 right)
    · rw [ite_eq_right ok]
      by_cases maybe : (enough minimum a.high b.low || enough minimum b.high a.low)
      · rw [ite_eq_left maybe]
        simp only [Bool.or_eq_true,beq_iff_eq] at ok
        grind
      · rw [ite_eq_right maybe]
        have reject : ¬minimum ≤ Contrast.ratio x y := by
          intro accepted
          apply maybe
          rw [Bool.or_eq_true]
          exact (iff.mp accepted).imp (enough_mono pos hx.2 hy.1) (enough_mono pos hy.2 hx.1)
        grind

/-- Check two opaque sRGB colors without rounding the contrast ratio. -/
def contrast (a b : RGB) (minimum : Rat) (iterations : Nat := 24) : Verdict :=
  compareBounds (luminance a iterations) (luminance b iterations) minimum

/-- A definite answer holds for every pair of rational luminances inside the bounds. -/
theorem contrast_spec (a b : RGB) (minimum : Rat) (iterations : Nat) {x y : Rat}
    (hx : (luminance a iterations).contains x) (hy : (luminance b iterations).contains y) :
    match contrast a b minimum iterations with
    | .pass => minimum ≤ Contrast.ratio x y
    | .fail => Contrast.ratio x y < minimum
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 :=
  compareBounds_spec minimum (Rat.le_trans (luminance_valid ..).1 hx.1)
    (Rat.le_trans (luminance_valid ..).1 hy.1) hx hy

/-- A linear-light background transition with constant opaque ink.
The endpoints may appear in either order. -/
def ramp (ink start stop minimum : Rat) : Contrast :=
  ⟨ink,min start stop,max start stop,minimum⟩

private theorem ramp_iff {x a b r : Rat} (hx : 0 ≤ x) (tx : x ≤ 1)
    (ha : 0 ≤ a) (ta : a ≤ 1) (hb : 0 ≤ b) (tb : b ≤ 1) (hr : 1 < r) :
    (ramp x a b r).passes ↔
      (enough r x a ∧ enough r x b) ∨ (enough r a x ∧ enough r b x) := by
  have ok : (ramp x a b r).valid := by simp [Contrast.valid,ramp]; grind
  rw [Contrast.passes_iff]
  constructor
  · intro h
    have atA := h.2 a (by simp [ramp]; grind) (by simp [ramp]; grind)
    have atB := h.2 b (by simp [ramp]; grind) (by simp [ramp]; grind)
    change r ≤ Contrast.ratio x a at atA
    change r ≤ Contrast.ratio x b at atB
    rw [Contrast.ratio_ge_iff hx ha] at atA
    rw [Contrast.ratio_ge_iff hx hb] at atB
    have outside : ¬ (min a b ≤ x ∧ x ≤ max a b) := by
      intro between
      have self : r ≤ Contrast.ratio x x := h.2 x between.1 between.2
      rw [Contrast.ratio_ge_iff hx hx] at self
      have := Rat.mul_lt_mul_of_pos_right hr (show 0 < x + 1/20 by grind)
      grind
    simp only [enough,decide_eq_true_eq]
    grind
  · intro h
    refine ⟨ok,fun y lo hi => ?_⟩
    simp only [ramp] at lo hi ⊢
    apply (either_way hx (by grind) (by grind)).mpr
    rcases h with light | dark
    · left
      by_cases le : y ≤ a
      · exact enough_mono (by grind) (by grind) le light.1
      · exact enough_mono (by grind) (by grind) (by grind) light.2
    · right
      by_cases le : a ≤ y
      · exact enough_mono (by grind) le (by grind) dark.1
      · exact enough_mono (by grind) (by grind) (by grind) dark.2

private def checkRamp (x a b : Bounds) (r : Rat) : Verdict :=
  if r < 1 then .invalid
  else if r == 1 ||
    (enough r x.low a.high && enough r x.low b.high) ||
    (enough r a.low x.high && enough r b.low x.high) then .pass
  else if (enough r x.high a.low && enough r x.high b.low) ||
    (enough r a.high x.low && enough r b.high x.low) then .uncertain
  else .fail

/-- Check the entire linear-light transition between two opaque sRGB backgrounds. -/
def rampContrast (ink start stop : RGB) (minimum : Rat) (iterations : Nat := 24) :=
  checkRamp (luminance ink iterations) (luminance start iterations) (luminance stop iterations) minimum

private theorem checkRamp_spec {i s t : Bounds} {x a b : Rat} (r : Rat)
    (vi : i.valid) (vs : s.valid) (vt : t.valid)
    (ix : i.contains x) (sa : s.contains a) (tb : t.contains b) :
    match checkRamp i s t r with
    | .pass => (ramp x a b r).passes = true
    | .fail => (ramp x a b r).passes = false
    | .uncertain => 1 < r
    | .invalid => r < 1 := by
  have hx := Rat.le_trans vi.1 ix.1
  have ha := Rat.le_trans vs.1 sa.1
  have hb := Rat.le_trans vt.1 tb.1
  have tx := Rat.le_trans ix.2 vi.2.2
  have ta := Rat.le_trans sa.2 vs.2.2
  have top := Rat.le_trans tb.2 vt.2.2
  unfold checkRamp
  by_cases invalid : r < 1
  · rw [ite_eq_left invalid]; exact invalid
  rw [ite_eq_right invalid]
  have pos : 1 ≤ r := by grind
  by_cases certain : (r == 1 ||
    (enough r i.low s.high && enough r i.low t.high) ||
    (enough r s.low i.high && enough r t.low i.high))
  · rw [ite_eq_left certain]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at certain
    by_cases eq : r = 1
    · subst r
      rw [Contrast.passes_iff]
      refine ⟨by simp [Contrast.valid,ramp]; grind,fun y lo hi => ?_⟩
      simp only [ramp] at lo hi ⊢
      rw [Contrast.ratio_ge_iff hx (by grind)]
      grind
    rcases certain with (h | light) | dark
    · contradiction
    · exact (ramp_iff hx tx ha ta hb top (by grind)).mpr (.inl
        ⟨enough_mono pos ix.1 sa.2 light.1,enough_mono pos ix.1 tb.2 light.2⟩)
    · exact (ramp_iff hx tx ha ta hb top (by grind)).mpr (.inr
        ⟨enough_mono pos sa.1 ix.2 dark.1,enough_mono pos tb.1 ix.2 dark.2⟩)
  rw [ite_eq_right certain]
  have gt : 1 < r := by simp only [Bool.or_eq_true,beq_iff_eq] at certain; grind
  by_cases possible : ((enough r i.high s.low && enough r i.high t.low) ||
    (enough r s.high i.low && enough r t.high i.low))
  · rw [ite_eq_left possible]; exact gt
  · rw [ite_eq_right possible]
    apply Bool.eq_false_iff.mpr
    intro h
    apply possible
    simp only [Bool.or_eq_true,Bool.and_eq_true]
    rcases (ramp_iff hx tx ha ta hb top gt).mp h with light | dark
    · exact .inl ⟨enough_mono pos ix.2 sa.1 light.1,enough_mono pos ix.2 tb.1 light.2⟩
    · exact .inr ⟨enough_mono pos sa.2 ix.1 dark.1,enough_mono pos tb.2 ix.1 dark.2⟩

theorem rampContrast_spec (ink start stop : RGB) (minimum : Rat) (iterations : Nat) {x a b : Rat}
    (hx : (luminance ink iterations).contains x) (ha : (luminance start iterations).contains a)
    (hb : (luminance stop iterations).contains b) :
    match rampContrast ink start stop minimum iterations with
    | .pass => (ramp x a b minimum).passes = true
    | .fail => (ramp x a b minimum).passes = false
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 :=
  checkRamp_spec minimum (luminance_valid ..) (luminance_valid ..) (luminance_valid ..) hx ha hb

-- Use the same background for the blend and the contrast comparison.
private def lighter (a r x y : Rat) := enough r (Contrast.blend x a y) y
private def darker (a r x y : Rat) := enough r y (Contrast.blend x a y)

private theorem lighter_mono {a r x y u v : Rat} (alpha : 0 ≤ a) (threshold : 1 ≤ r)
    (ink : x ≤ u) (scene : v ≤ y) (pass : lighter a r x y) : lighter a r u v := by
  have := Rat.mul_nonneg alpha (show 0 ≤ u - x by grind)
  have := Rat.mul_nonneg (show 0 ≤ r - 1 + a by grind) (show 0 ≤ y - v by grind)
  simp only [lighter,enough,Contrast.blend] at *
  grind

private theorem darker_mono {a r x y u v : Rat} (alpha : 0 ≤ a) (threshold : 1 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ink : u ≤ x) (scene : y ≤ v)
    (pass : darker a r x y) : darker a r u v := by
  simp only [darker,enough,Contrast.blend] at *
  have pos : 0 ≤ r * a := Rat.mul_nonneg (by grind) alpha
  have slope : 0 ≤ 1 - r * (1 - a) := by
    have := Rat.mul_nonneg pos hx
    apply Rat.not_lt.mp
    intro bad
    have := Rat.mul_pos (show 0 < r * (1 - a) - 1 by grind) (show 0 < y + 1/20 by grind)
    grind
  have := Rat.mul_nonneg pos (show 0 ≤ x - u by grind)
  have := Rat.mul_nonneg slope (show 0 ≤ v - y by grind)
  grind

private def checkInk (ink scene : Bounds) (a r : Rat) : Verdict :=
  if a < 0 ∨ 1 < a ∨ r < 1 then .invalid
  else if r == 1 || lighter a r ink.low scene.high || darker a r ink.high scene.low then .pass
  else if lighter a r ink.high scene.low || darker a r ink.low scene.high then .uncertain
  else .fail

/-- Composite translucent sRGB ink over an opaque sRGB scene in linear light.
Invalid opacity or a threshold below one returns invalid. Uncertain means the
luminance intervals do not decide the comparison at this precision. -/
def inkContrast (ink scene : RGB) (opacity minimum : Rat) (iterations : Nat := 24) : Verdict :=
  checkInk (luminance ink iterations) (luminance scene iterations) opacity minimum

/-- Every definite verdict holds for all rational luminances in the two intervals. -/
theorem inkContrast_spec (ink scene : RGB) (a r : Rat) (iterations : Nat) {x y : Rat}
    (hx : (luminance ink iterations).contains x) (hy : (luminance scene iterations).contains y) :
    match inkContrast ink scene a r iterations with
    | .pass => r ≤ Contrast.ratio (Contrast.blend x a y) y
    | .fail => Contrast.ratio (Contrast.blend x a y) y < r
    | .uncertain => 1 < r
    | .invalid => a < 0 ∨ 1 < a ∨ r < 1 := by
  unfold inkContrast checkInk
  let i := luminance ink iterations
  let b := luminance scene iterations
  by_cases valid : a < 0 ∨ 1 < a ∨ r < 1
  · rw [ite_eq_left valid]; exact valid
  · rw [ite_eq_right valid]
    have alpha : 0 ≤ a := by grind
    have threshold : 1 ≤ r := by grind
    have ix := (luminance_valid ink iterations).1
    have sy := (luminance_valid scene iterations).1
    have nx := Rat.le_trans ix hx.1
    have ny := Rat.le_trans sy hy.1
    have nb : 0 ≤ Contrast.blend x a y := by
      have := Rat.mul_nonneg alpha nx
      have := Rat.mul_nonneg (show 0 ≤ 1 - a by grind) ny
      unfold Contrast.blend
      grind
    have iff := either_way nb ny threshold
    by_cases ok : (r == 1 || lighter a r i.low b.high || darker a r i.high b.low)
    · rw [ite_eq_left ok]
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      apply iff.mpr
      rcases ok with (rfl | light) | dark
      · simp [enough]; grind
      · exact .inl (lighter_mono alpha threshold hx.1 hy.2 light)
      · exact .inr (darker_mono alpha threshold (Rat.le_trans nx hx.2) sy hx.2 hy.1 dark)
    · rw [ite_eq_right ok]
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      by_cases impossible : (lighter a r i.high b.low || darker a r i.low b.high)
      · rw [ite_eq_left impossible]; grind
      · rw [ite_eq_right impossible]
        apply Rat.not_le.mp
        intro pass
        apply impossible
        rw [Bool.or_eq_true]
        exact (iff.mp pass).imp (lighter_mono alpha threshold hx.2 hy.1)
          (darker_mono alpha threshold nx ny hx.1 hy.2)

/-- Opaque ink gives the same verdict as the two-color check at every precision. -/
@[simp] theorem inkContrast_opaque (ink scene : RGB) (minimum : Rat) (iterations : Nat) :
    inkContrast ink scene 1 minimum iterations = contrast ink scene minimum iterations := by
  simp [show ¬(1 : Rat) < 0 by decide,inkContrast,checkInk,contrast,compareBounds,lighter,darker,Contrast.blend,
    Rat.sub_self,Rat.one_mul,Rat.add_zero]

/-- The more precise luminance interval lies inside the earlier interval. -/
theorem luminance_refines (color : RGB) {m n : Nat} (le : m ≤ n) :
    (luminance color m).low ≤ (luminance color n).low ∧
    (luminance color n).high ≤ (luminance color m).high := by
  have := channel_refines color.red le
  have := channel_refines color.green le
  have := channel_refines color.blue le
  simp only [luminance,RGB.weighted]
  grind

private theorem stable {p q u v : Bool} (sure : p → q) (possible : v → u) (sound : q → p ∨ u)
    (decided : (if p then Verdict.pass else if u then .uncertain else .fail) ≠ .uncertain) :
    (if q then Verdict.pass else if v then .uncertain else .fail) =
      (if p then Verdict.pass else if u then .uncertain else .fail) := by
  grind

/-- Increasing the precision preserves every definite translucent ink verdict. -/
theorem inkContrast_stable (ink scene : RGB) (a r : Rat) {m n : Nat} (le : m ≤ n)
    (decided : inkContrast ink scene a r m ≠ .uncertain) :
    inkContrast ink scene a r n = inkContrast ink scene a r m := by
  unfold inkContrast checkInk at *
  by_cases bad : a < 0 ∨ 1 < a ∨ r < 1
  · simp [bad]
  simp only [ite_eq_right bad] at decided ⊢
  have alpha : 0 ≤ a := by grind
  have threshold : 1 ≤ r := by grind
  have i := luminance_refines ink le
  have s := luminance_refines scene le
  have im := luminance_valid ink m
  have sm := luminance_valid scene m
  have fine := luminance_valid ink n
  have bg := luminance_valid scene n
  refine stable ?_ ?_ ?_ decided <;> simp only [Bool.or_eq_true]
  · exact Or.imp (Or.imp id (lighter_mono alpha threshold i.1 s.2))
      (darker_mono alpha threshold (Rat.le_trans im.1 im.2.1) sm.1 i.2 s.1)
  · exact Or.imp (lighter_mono alpha threshold i.2 s.1)
      (darker_mono alpha threshold fine.1 (Rat.le_trans bg.1 bg.2.1) i.1 s.2)
  · rintro ((one | light) | dark)
    · exact .inl (.inl (.inl one))
    · exact .inr (.inl (lighter_mono alpha threshold (Rat.le_trans fine.2.1 i.2)
        (Rat.le_trans s.1 bg.2.1) light))
    · exact .inr (.inr (darker_mono alpha threshold (Rat.le_trans fine.1 fine.2.1) bg.1
        (Rat.le_trans i.1 fine.2.1) (Rat.le_trans bg.2.1 s.2) dark))

/-- Increasing the precision preserves every definite opaque verdict. -/
theorem contrast_stable (ink scene : RGB) (r : Rat) {m n : Nat} (le : m ≤ n)
    (decided : contrast ink scene r m ≠ .uncertain) :
    contrast ink scene r n = contrast ink scene r m := by
  simpa using inkContrast_stable ink scene 1 r le (by simpa using decided)

/-- Increasing the precision preserves every definite background transition verdict. -/
theorem rampContrast_stable (ink start stop : RGB) (r : Rat) {m n : Nat} (le : m ≤ n)
    (decided : rampContrast ink start stop r m ≠ .uncertain) :
    rampContrast ink start stop r n = rampContrast ink start stop r m := by
  unfold rampContrast checkRamp at *
  by_cases bad : r < 1
  · simp [bad]
  simp only [ite_eq_right bad] at decided ⊢
  have t := Rat.not_lt.mp bad
  have i := luminance_refines ink le
  have a := luminance_refines start le
  have b := luminance_refines stop le
  have x := (luminance_valid ink n).2.1
  have y := (luminance_valid start n).2.1
  have z := (luminance_valid stop n).2.1
  refine stable ?_ ?_ ?_ decided <;> simp only [Bool.or_eq_true,Bool.and_eq_true]
  · exact Or.imp (Or.imp id (And.imp (enough_mono t i.1 a.2) (enough_mono t i.1 b.2)))
      (And.imp (enough_mono t a.1 i.2) (enough_mono t b.1 i.2))
  · exact Or.imp (And.imp (enough_mono t i.2 a.1) (enough_mono t i.2 b.1))
      (And.imp (enough_mono t a.2 i.1) (enough_mono t b.2 i.1))
  · rintro ((one | light) | dark)
    · exact .inl (.inl (.inl one))
    · exact .inr (.inl ⟨enough_mono t (Rat.le_trans x i.2) (Rat.le_trans a.1 y) light.1,
        enough_mono t (Rat.le_trans x i.2) (Rat.le_trans b.1 z) light.2⟩)
    · exact .inr (.inr ⟨enough_mono t (Rat.le_trans y a.2) (Rat.le_trans i.1 x) dark.1,
        enough_mono t (Rat.le_trans z b.2) (Rat.le_trans i.1 x) dark.2⟩)

-- A short first pass avoids decoding all channels at full precision for easy cases.
private def quick (check : Nat → Verdict) (n : Nat) : Verdict :=
  if n < 12 then check n else
    match check 6 with
    | .uncertain => check n
    | verdict => verdict

private theorem quick_eq (check : Nat → Verdict)
    (preserve : ∀ {m n : Nat}, m ≤ n → check m ≠ .uncertain → check n = check m) (n : Nat) :
    check n = quick check n := by
  unfold quick
  split
  · rfl
  · cases h : check 6 with
    | uncertain => rfl
    | _ => exact (preserve (m := 6) (by omega) (by simp [h])).trans h

private def fastContrast (ink scene : RGB) (r : Rat) :=
  quick fun n => compareBounds (luminance ink n) (luminance scene n) r

private def fastInk (ink scene : RGB) (a r : Rat) :=
  quick fun n => checkInk (luminance ink n) (luminance scene n) a r

private def fastRamp (ink start stop : RGB) (r : Rat) :=
  quick fun n => checkRamp (luminance ink n) (luminance start n) (luminance stop n) r

@[csimp] private theorem contrast_fast : @contrast = fastContrast := by
  funext ink scene r n
  exact quick_eq (fun k => contrast ink scene r k) (contrast_stable ink scene r) n

@[csimp] private theorem inkContrast_fast : @inkContrast = fastInk := by
  funext ink scene a r n
  exact quick_eq (fun k => inkContrast ink scene a r k) (inkContrast_stable ink scene a r) n

@[csimp] private theorem rampContrast_fast : @rampContrast = fastRamp := by
  funext ink start stop r n
  exact quick_eq (fun k => rampContrast ink start stop r k) (rampContrast_stable ink start stop r) n
end Gamelib.SRGB
