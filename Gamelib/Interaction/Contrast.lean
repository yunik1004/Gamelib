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

theorem ratio_ge_either {x y r : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 1 ≤ r) :
    r ≤ Contrast.ratio x y ↔ r * (y + 1/20) ≤ x + 1/20 ∨ r * (x + 1/20) ≤ y + 1/20 := by
  rw [Contrast.ratio_ge_iff hx hy]
  have mono (a b : Rat) (le : a ≤ b) :=
    Rat.mul_le_mul_of_nonneg_left (c := r) (show a + 1/20 ≤ b + 1/20 by grind) (by grind)
  split
  · rename_i h
    have := mono _ _ h
    grind
  · have := mono y x (by grind)
    grind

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

/-- Check translucent ink composited in linear light over the scene. -/
def inkPasses (opacity : Rat) : Bool :=
  c.valid && 0 ≤ opacity && opacity ≤ 1 &&
    c.minimum ≤ ratio (blend c.ink opacity c.worst) c.worst

private theorem blend_nonneg {ink a b : Rat} (i : 0 ≤ ink) (x : 0 ≤ a)
    (y : a ≤ 1) (z : 0 ≤ b) : 0 ≤ blend ink a b := by
  have := Rat.mul_nonneg x i
  have := Rat.mul_nonneg (show 0 ≤ 1 - a by grind) z
  unfold blend
  grind

private theorem light_iff {ink a b r : Rat} (i : b ≤ ink) (h : 0 ≤ b)
    (x : 0 ≤ a) (y : a ≤ 1) :
    r ≤ ratio (blend ink a b) b ↔ (r - 1) * (b + 1/20) ≤ a * (ink - b) := by
  rw [ratio_ge_iff (blend_nonneg (by grind) x y h) h]
  have := Rat.mul_nonneg x (show 0 ≤ ink - b by grind)
  unfold blend
  split <;> grind

private theorem dark_iff {ink a b r : Rat} (i : ink ≤ b) (h : 0 ≤ ink)
    (x : 0 ≤ a) (y : a ≤ 1) :
    r ≤ ratio (blend ink a b) b ↔ (r - 1) * (b + 1/20) ≤ a * (r * (b - ink)) := by
  rw [ratio_ge_iff (blend_nonneg h x y (by grind)) (by grind)]
  have := Rat.mul_nonneg x (show 0 ≤ b - ink by grind)
  unfold blend
  split <;> grind

theorem inkPasses_iff (a : Rat) : c.inkPasses a ↔ c.valid ∧ 0 ≤ a ∧ a ≤ 1 ∧
    ∀ b, c.low ≤ b → b ≤ c.high → c.minimum ≤ ratio (blend c.ink a b) b := by
  simp only [inkPasses,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨ok,x⟩,y⟩,pass⟩
    refine ⟨ok,x,y,?_⟩
    intro b lo hi
    obtain ⟨left,right⟩ := c.worst_mem ok
    simp [valid] at ok
    by_cases lighter : b ≤ c.ink
    · have hw : b ≤ c.worst ∧ c.worst ≤ c.ink := by unfold worst; grind
      rw [light_iff hw.2 (by grind) x y] at pass
      rw [light_iff lighter (by grind) x y]
      have := Rat.mul_nonneg (show 0 ≤ c.minimum - 1 by grind) (show 0 ≤ c.worst - b by grind)
      have := Rat.mul_nonneg x (show 0 ≤ c.worst - b by grind)
      grind
    · have hw : c.ink ≤ c.worst ∧ c.worst ≤ b := by unfold worst; grind
      rw [dark_iff hw.1 (by grind) x y] at pass
      rw [dark_iff (by grind) (by grind) x y]
      have slope : 0 ≤ a * c.minimum - (c.minimum - 1) := by
        have := Rat.mul_nonneg (Rat.mul_nonneg x (show 0 ≤ c.minimum by grind))
          (show 0 ≤ c.ink by grind)
        have := Rat.mul_nonneg x (show 0 ≤ c.minimum by grind)
        apply Classical.byContradiction
        intro neg
        have := Rat.mul_nonneg (show 0 ≤ c.minimum - 1 - a * c.minimum by grind)
          (show 0 ≤ c.worst by grind)
        grind
      have := Rat.mul_nonneg slope (show 0 ≤ b - c.worst by grind)
      grind
  · rintro ⟨ok,x,y,pass⟩
    exact ⟨⟨⟨ok,x⟩,y⟩,pass _ (c.worst_mem ok).1 (c.worst_mem ok).2⟩

private def inkThreshold : Rat :=
  let gap := if c.worst ≤ c.ink then c.ink - c.worst else c.minimum * (c.worst - c.ink)
  (c.minimum - 1) * (c.worst + 1/20) / gap

/-- Least passing foreground opacity in [0,1]. Invalid contrast inputs
and thresholds that even opaque ink cannot reach give none. -/
def minimumInkOpacity : Option Rat :=
  if !c.valid then none
  else if c.minimum == 1 then some 0
  else if c.ink == c.worst then none
  else if c.inkThreshold ≤ 1 then some c.inkThreshold else none

private theorem threshold_bound {n d a : Rat} (pos : 0 < d) :
    n / d ≤ a ↔ n ≤ a * d := by
  have := Rat.lt_div_iff (a := a) (b := n) pos
  grind

private theorem threshold_spec (ok : c.valid) (ne : c.ink ≠ c.worst) :
    0 ≤ c.inkThreshold ∧ ∀ a, 0 ≤ a → a ≤ 1 →
      (c.inkPasses a ↔ c.inkThreshold ≤ a) := by
  obtain ⟨lo,_⟩ := c.worst_mem ok
  have valid := ok
  simp [Contrast.valid] at valid
  have pos := Rat.mul_nonneg (show 0 ≤ c.minimum - 1 by grind)
    (show 0 ≤ c.worst + 1/20 by grind)
  unfold inkThreshold
  dsimp only
  split
  · rename_i light
    have gap : 0 < c.ink - c.worst := by grind
    refine ⟨(div_bound gap).mpr (by grind),?_⟩
    intro a x y
    simp only [inkPasses,ok,x,y,decide_true,Bool.true_and,decide_eq_true_eq]
    rw [light_iff light (by grind) x y,threshold_bound gap]
  · have gap := Rat.mul_pos (show 0 < c.minimum by grind) (show 0 < c.worst - c.ink by grind)
    refine ⟨(div_bound gap).mpr (by grind),?_⟩
    intro a x y
    simp only [inkPasses,ok,x,y,decide_true,Bool.true_and,decide_eq_true_eq]
    rw [dark_iff (by grind) (by grind) x y,threshold_bound gap]

theorem minimumInkOpacity_spec (a : Rat) :
    c.inkPasses a ↔ ∃ least, c.minimumInkOpacity = some least ∧ least ≤ a ∧ a ≤ 1 := by
  by_cases ok : c.valid
  · obtain ⟨lo,_⟩ := c.worst_mem ok
    have valid := ok
    simp [Contrast.valid] at valid
    by_cases one : c.minimum = 1
    · simp [minimumInkOpacity,ok,one,inkPasses]
      intro x y
      rw [ratio_ge_iff (blend_nonneg (by grind) x y (by grind)) (by grind)]
      grind
    by_cases eq : c.ink = c.worst
    · simp [minimumInkOpacity,ok,one,eq,inkPasses]
      intro x y
      have wrong := light_iff (ink := c.worst) (b := c.worst) (r := c.minimum)
        (by grind) (by grind) x y
      have := Rat.mul_nonneg (show 0 ≤ c.minimum - 1 by grind) (show 0 ≤ c.worst by grind)
      grind
    obtain ⟨positive,spec⟩ := c.threshold_spec ok eq
    simp [minimumInkOpacity,ok,one,eq]
    have bounds : c.inkPasses a → 0 ≤ a ∧ a ≤ 1 := by simp [inkPasses]; grind
    grind
  · simp [minimumInkOpacity,ok,inkPasses]

theorem minimumInkOpacity_optimal {least : Rat} (hit : c.minimumInkOpacity = some least) :
    c.inkPasses least ∧ ∀ a, c.inkPasses a → least ≤ a := by
  have top : least ≤ 1 := by
    unfold minimumInkOpacity at hit
    split at hit <;> grind
  exact ⟨(c.minimumInkOpacity_spec _).mpr ⟨least,hit,by grind,top⟩,
    fun a pass => by obtain ⟨v,eq,le,_⟩ := (c.minimumInkOpacity_spec a).mp pass; grind⟩

/-- Check every foreground opacity between two endpoints, in either order. -/
def fadePasses (start finish : Rat) :=
  c.inkPasses (min start finish) && max start finish ≤ 1

theorem fadePasses_iff (start finish : Rat) :
    c.fadePasses start finish ↔
      ∀ a, min start finish ≤ a → a ≤ max start finish → c.inkPasses a := by
  simp only [fadePasses,Bool.and_eq_true,decide_eq_true_eq,minimumInkOpacity_spec]
  constructor
  · rintro ⟨⟨least,hit,lo,_⟩,hi⟩ a left right
    exact ⟨least,hit,by grind,by grind⟩
  · intro all
    have le : min start finish ≤ max start finish := by grind
    obtain ⟨_,_,_,hi⟩ := all _ le (by grind)
    exact ⟨all _ (by grind) le,hi⟩

theorem inkPasses_opaque : c.inkPasses 1 = c.passes := by
  simp [inkPasses,passes,blend,show (0 : Rat) ≤ 1 by decide,show (1 : Rat) - 1 = 0 by grind, Rat.add_zero]

theorem minimumInkOpacity_none : c.minimumInkOpacity = none ↔ c.passes = false := by
  rw [← inkPasses_opaque,Bool.eq_false_iff,Ne,minimumInkOpacity_spec]
  cases h : c.minimumInkOpacity with
  | none => simp
  | some least =>
    have pass := (c.minimumInkOpacity_optimal h).1
    have top := ((c.inkPasses_iff _).mp pass).2.2.1
    simp [top]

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
