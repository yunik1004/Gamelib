import Gamelib.Interaction.Interface

namespace Gamelib

/-- Relative luminance from three linear-light channels in the sRGB primaries. -/
def RGB.weighted (r g b : Rat) := 2126/10000 * r + 7152/10000 * g + 722/10000 * b

/-- The caller decodes each byte to linear light in the sRGB primaries.
Reject out-of-range channels before weighting them. -/
def RGB.relativeLuminance (color : RGB) (linear : UInt8 → Rat) : Option Rat :=
  let r := linear color.red
  let g := linear color.green
  let b := linear color.blue
  if 0 ≤ r && r ≤ 1 && 0 ≤ g && g ≤ 1 && 0 ≤ b && b ≤ 1 then
    some (weighted r g b)
  else none

theorem RGB.relativeLuminance_bounds (color : RGB) (linear : UInt8 → Rat) {y : Rat}
    (ok : color.relativeLuminance linear = some y) : 0 ≤ y ∧ y ≤ 1 := by
  simp [relativeLuminance,weighted] at ok
  grind

/-- An opaque foreground over a closed interval of background relative luminances.
The caller supplies linear-light values in [0,1] and an inclusive ratio threshold. -/
structure Contrast where
  ink : Rat
  low : Rat
  high : Rat
  minimum : Rat
  deriving Repr, DecidableEq

namespace Contrast

def ratio (a b : Rat) : Rat :=
  if a ≤ b then (b + 1/20) / (a + 1/20) else (a + 1/20) / (b + 1/20)

variable (c : Contrast)

def valid : Bool :=
  0 ≤ c.ink && c.ink ≤ 1 && 0 ≤ c.low && c.low ≤ c.high && c.high ≤ 1 && 1 ≤ c.minimum

/-- A background matching the ink gives a ratio of one even when both endpoints pass. -/
def worst : Rat :=
  if c.ink < c.low then c.low else if c.high < c.ink then c.high else c.ink

def passes : Bool := c.valid && c.minimum ≤ ratio c.ink c.worst

private theorem div_bound {a b r : Rat} (pos : 0 < b) :
    r ≤ a / b ↔ r * b ≤ a := by
  have := Rat.div_lt_iff (a := a) (c := r) pos
  grind

theorem ratio_ge_iff {a b r : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    r ≤ ratio a b ↔
      if a ≤ b then r * (a + 1/20) ≤ b + 1/20 else r * (b + 1/20) ≤ a + 1/20 := by
  unfold ratio
  split <;> exact div_bound (by grind)

theorem worst_mem (ok : c.valid) : c.low ≤ c.worst ∧ c.worst ≤ c.high := by
  simp [valid] at ok
  unfold worst
  grind

theorem passes_iff : c.passes ↔ c.valid ∧
    ∀ b, c.low ≤ b → b ≤ c.high → c.minimum ≤ ratio c.ink b := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,pass⟩
    refine ⟨ok,?_⟩
    intro b lo hi
    obtain ⟨left,right⟩ := c.worst_mem ok
    simp [valid] at ok
    rw [ratio_ge_iff (by grind) (by grind)] at pass ⊢
    have mono (x y : Rat) (h : x ≤ y) :=
      Rat.mul_le_mul_of_nonneg_left (c := c.minimum)
        (show x + 1/20 ≤ y + 1/20 by grind) (by grind)
    by_cases lower : c.ink < c.low
    · simp [worst,lower] at pass
      grind
    by_cases higher : c.high < c.ink
    · have := mono b c.high hi
      simp [worst,lower,higher] at pass
      grind
    · have down := mono b c.ink
      simp [worst,lower,higher] at pass
      split
      · grind
      · have := down (by grind)
        grind
  · rintro ⟨ok,h⟩
    exact ⟨ok,h _ (c.worst_mem ok).1 (c.worst_mem ok).2⟩

/-- Linear-light source-over compositing of a uniform panel over an opaque scene. -/
def blend (shade opacity scene : Rat) := opacity * shade + (1 - opacity) * scene

private theorem blend_mono {shade opacity a b : Rat} (top : opacity ≤ 1) (le : a ≤ b) :
    blend shade opacity a ≤ blend shade opacity b := by
  unfold blend
  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left le (by grind))

/-- Invalid input produces no composite, even when an opaque panel would hide the scene. -/
def overlay (shade opacity : Rat) : Option Contrast :=
  if c.valid && 0 ≤ shade && shade ≤ 1 && 0 ≤ opacity && opacity ≤ 1 then
    some {c with low := blend shade opacity c.low, high := blend shade opacity c.high}
  else none

theorem overlay_sound {shade opacity : Rat} {out : Contrast}
    (made : c.overlay shade opacity = some out) :
    out.valid ∧ ∀ b, c.low ≤ b → b ≤ c.high →
      out.low ≤ blend shade opacity b ∧ blend shade opacity b ≤ out.high := by
  unfold overlay at made
  split at made
  · rename_i h
    cases Option.some.inj made
    simp [valid] at h
    have top : opacity ≤ 1 := by grind
    have nonneg : 0 ≤ opacity := by grind
    constructor
    · have low := blend_mono (shade := shade) top (show 0 ≤ c.low by grind)
      have ordered := blend_mono (shade := shade) top (show c.low ≤ c.high by grind)
      have high := blend_mono (shade := shade) top (show c.high ≤ 1 by grind)
      have pos := Rat.mul_nonneg nonneg (show 0 ≤ shade by grind)
      have cap := Rat.mul_le_mul_of_nonneg_left (show shade ≤ 1 by grind) nonneg
      simp [valid,blend] at low ordered high cap ⊢
      grind
    · exact fun _ lo hi => ⟨blend_mono top lo,blend_mono top hi⟩
  · contradiction

theorem overlay_passes {shade opacity : Rat} {out : Contrast}
    (made : c.overlay shade opacity = some out) (pass : out.passes)
    {b : Rat} (lo : c.low ≤ b) (hi : b ≤ c.high) :
    c.minimum ≤ ratio c.ink (blend shade opacity b) := by
  obtain ⟨left,right⟩ := (c.overlay_sound made).2 b lo hi
  have result := (out.passes_iff.mp pass).2 _ left right
  unfold overlay at made
  split at made
  · cases Option.some.inj made; exact result
  · contradiction

/-- Try the designer's opacity choices in order. Invalid choices are skipped. -/
def firstOpacity (shade : Rat) (choices : List Rat) :=
  choices.find? fun a => (c.overlay shade a).any passes

theorem firstOpacity_spec (shade : Rat) (choices : List Rat) (a : Rat) :
    c.firstOpacity shade choices = some a ↔
      (∃ out, c.overlay shade a = some out ∧ out.passes) ∧
      ∃ before after, choices = before ++ a :: after ∧
        ∀ x ∈ before, ∀ out, c.overlay shade x = some out → ¬out.passes := by
  simp [firstOpacity,List.find?_eq_some_iff_append,Option.any_eq_true,Option.any_eq_false]

end Contrast
inductive ContrastIssue (Id : Type) where
  | missing (widget : Id)
  | invalid (widget : Id)
  | low (widget : Id) (background actual required : Rat)
  deriving Repr, DecidableEq

namespace Panel

variable {I C K A : Type} (p : Panel I C K A) (style : C → I → Option Contrast)

private def contrastIssue (ctx : C) (w : Widget I C K A) : Option (ContrastIssue I) :=
  match style ctx w.id with
  | none => some (.missing w.id)
  | some c =>
    if !c.valid then some (.invalid w.id)
    else if c.passes then none
    else some (.low w.id c.worst (Contrast.ratio c.ink c.worst) c.minimum)

/-- Audit every visible widget in declaration order, including disabled controls. -/
def contrastIssues (ctx : C) :=
  (p.shown ctx).filterMap (contrastIssue style ctx)

def readable : Check C :=
  ⟨"visible widget contrast",fun ctx => (p.contrastIssues style ctx).isEmpty⟩

theorem readable_iff (ctx : C) :
    (p.readable style).test ctx ↔
      ∀ w ∈ p.shown ctx, ∃ c, style ctx w.id = some c ∧ c.valid ∧
        ∀ b, c.low ≤ b → b ≤ c.high → c.minimum ≤ Contrast.ratio c.ink b := by
  have single (w : Widget I C K A) :
      contrastIssue style ctx w = none ↔ ∃ c, style ctx w.id = some c ∧ c.passes := by
    cases h : style ctx w.id with
    | none => simp [contrastIssue,h]
    | some c =>
      by_cases ok : c.valid
      · simp [contrastIssue,h,ok]
      · simp [contrastIssue,h,ok,Contrast.passes]
  simp [readable,contrastIssues,List.filterMap_eq_nil_iff,single,Contrast.passes_iff]

end Panel
end Gamelib
