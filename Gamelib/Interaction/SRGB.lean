import Gamelib.Interaction.Contrast

namespace Gamelib.SRGB

/-- Inclusive rational bounds for one linear channel or a relative luminance. -/
structure Bounds where
  low : Rat
  high : Rat
  deriving DecidableEq, Repr

def Bounds.contains (b : Bounds) (x : Rat) := b.low ≤ x ∧ x ≤ b.high

def Bounds.valid (b : Bounds) := 0 ≤ b.low ∧ b.low ≤ b.high ∧ b.high ≤ 1

private def bisect (target lo hi : Rat) : Nat → Bounds
  | 0 => ⟨lo,hi⟩
  | n+1 =>
    let mid := (lo + hi) / 2
    if mid^5 ≤ target then bisect target mid hi n else bisect target lo mid n

private theorem bisect_spec (target lo hi : Rat) (n : Nat) (start : 0 ≤ lo)
    (ordered : lo ≤ hi) (stop : hi ≤ 1) (left : lo^5 ≤ target) (right : target ≤ hi^5) :
    let b := bisect target lo hi n
    b.valid ∧ b.low^5 ≤ target ∧ target ≤ b.high^5 ∧
      (b.high - b.low) * 2^n = hi - lo := by
  induction n generalizing lo hi with
  | zero => simp [bisect,Bounds.valid,start,ordered,stop,left,right]
  | succ n ih =>
    rw [bisect]
    let mid := (lo + hi) / 2
    have l : lo ≤ mid := by unfold mid; grind
    have h : mid ≤ hi := by unfold mid; grind
    split
    · rename_i yes
      obtain ⟨ok,a,b,width⟩ := ih mid hi (by grind) h stop yes right
      refine ⟨ok,a,b,?_⟩
      rw [Rat.pow_succ,← Rat.mul_assoc,width]
      unfold mid
      grind
    · rename_i no
      obtain ⟨ok,a,b,width⟩ := ih lo mid start l (by grind) left (by grind)
      refine ⟨ok,a,b,?_⟩
      rw [Rat.pow_succ,← Rat.mul_assoc,width]
      unfold mid
      grind

def encoded (v : UInt8) : Rat := v.toNat / (255 : Rat)

def base (v : UInt8) : Rat := (encoded v + 55/1000) / (1055/1000)

/-- Bound the nonlinear branch by comparing fifth powers with the twelfth power
of the normalized input. Each iteration halves the interval. -/
def channel (v : UInt8) (iterations : Nat := 24) : Bounds :=
  if encoded v ≤ 4045/100000 then
    let y := encoded v / (1292/100)
    ⟨y,y⟩
  else if v == 255 then ⟨1,1⟩
  else bisect (base v ^ 12) 0 1 iterations

private theorem power_unit (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) (n : Nat) : x^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih lo
    grind

theorem channel_spec (v : UInt8) (iterations : Nat) :
    let b := channel v iterations
    b.valid ∧ (b.high - b.low) * 2^iterations ≤ 1 ∧
      if encoded v ≤ 4045/100000 then b.low = encoded v / (1292/100) ∧ b.high = b.low
      else b.low^5 ≤ base v ^ 12 ∧ base v ^ 12 ≤ b.high^5 := by
  have pos : 0 ≤ (v.toNat : Rat) := Rat.natCast_nonneg
  have cap : (v.toNat : Rat) ≤ 255 := by
    have le : v.toNat ≤ 255 := by have := v.toNat_lt; omega
    exact_mod_cast le
  unfold channel
  split
  · simp [Bounds.valid,encoded] at *
    grind
  · split
    · rename_i white
      have eq : v = 255 := by simpa using white
      subst v
      simp [Bounds.valid,show (1 : Rat) - 1 = 0 by grind]
      have eq : base 255 = 1 := by unfold base encoded; simp; grind
      rw [eq]
      grind
    · have lo : 0 ≤ base v := by unfold base encoded; grind
      have hi : base v ≤ 1 := by unfold base encoded; grind
      obtain ⟨ok,l,h,width⟩ := bisect_spec (base v ^ 12) 0 1 iterations
        (by decide) (by decide) (by decide)
        (by rw [show (0 : Rat)^5 = 0 by grind]; exact Rat.pow_nonneg lo)
        (by rw [show (1 : Rat)^5 = 1 by grind]; exact power_unit _ lo hi 12)
      exact ⟨ok,by rw [width]; grind,l,h⟩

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

private def enough (minimum light dark : Rat) : Bool :=
  minimum * (dark + 1/20) ≤ light + 1/20

/-- Both orientations are possible until the two luminance intervals separate. -/
private def compareBounds (a b : Bounds) (minimum : Rat) : Verdict :=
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
  rw [Contrast.ratio_ge_iff hx hy]
  have mono (a b : Rat) (le : a ≤ b) :=
    Rat.mul_le_mul_of_nonneg_left (c := r) (show a + 1/20 ≤ b + 1/20 by grind) (by grind)
  simp only [enough,decide_eq_true_eq]
  split
  · rename_i h
    have := mono _ _ h
    grind
  · have := mono y x (by grind)
    grind

private theorem compareBounds_spec {a b : Bounds} {x y : Rat} (minimum : Rat)
    (va : a.valid) (vb : b.valid) (hx : a.contains x) (hy : b.contains y) :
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
    have iff := either_way (x := x) (y := y) (Rat.le_trans va.1 hx.1) (Rat.le_trans vb.1 hy.1) pos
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
  compareBounds_spec minimum (luminance_valid ..) (luminance_valid ..) hx hy

end Gamelib.SRGB
