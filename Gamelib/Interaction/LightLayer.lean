import Gamelib.Interaction.SRGB
import Gamelib.Time.Fade.Thresholds
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Sampling

namespace Gamelib

open SRGB

/-- A uniform source over an opaque background in linear light. -/
structure LightLayer where
  slot : Window
  shade : Rat
  opacity : Rat := 1
  fade : Fade := {}
  shadeValid : 0 ≤ shade ∧ shade ≤ 1 := by decide +kernel
  opacityValid : 0 ≤ opacity ∧ opacity ≤ 1 := by decide +kernel
  deriving Repr

namespace LightLayer

private def gainRange (l : LightLayer) (w : Window) : Bounds :=
  let a := l.fade.gain l.slot w.start
  let b := l.fade.gain l.slot (w.stop-1)
  let hi := max a b
  ⟨min a b, if (l.fade.above l.slot hi).any (·.overlap w) then 1 else hi⟩

private theorem gainRange_contains (l : LightLayer) (w : Window) (t : Nat) (on : w.active t) :
    (l.gainRange w).contains (l.fade.gain l.slot t) := by
  let g := l.fade.gain l.slot
  have above (cap : Rat) (lo : 0 ≤ cap) (u : Nat) :
      (∃ v, l.fade.above l.slot cap = some v ∧ v.active u) ↔ cap < g u := by
    rw [Fade.above_iff]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    apply Classical.byContradiction
    intro off
    simp [g,Fade.gain_inactive _ off,Rat.not_lt.mpr lo] at h
  have start := (l.fade.gain_bounds l.slot w.start).1
  obtain ⟨lo,hi⟩ := l.fade.gain_bounds l.slot t
  simp only [gainRange,Bounds.contains]
  constructor
  · apply Rat.not_lt.mp
    intro bad
    rw [Rat.min_def] at bad
    obtain ⟨v,m,a⟩ := (above _ lo w.start).mpr (by unfold g; grind)
    obtain ⟨u,n,b⟩ := (above _ lo (w.stop-1)).mpr (by unfold g; grind)
    have := Option.some.inj (m.symm.trans n)
    subst u
    have mid : v.active t := by
      simp [Window.active] at a b on ⊢
      omega
    exact Rat.lt_irrefl ((above _ lo t).mp ⟨v,m,mid⟩)
  · split
    · exact hi
    · rename_i no
      apply Rat.not_lt.mp
      intro bad
      obtain ⟨v,m,a⟩ := (above _ (by rw [Rat.max_def]; grind) t).mpr bad
      have overlap := (v.shared w).mpr ⟨t,a,on⟩
      simp [m,overlap] at no

private theorem blend_range {s x a b c : Rat} (ab : a ≤ b) (bc : b ≤ c) :
    min (Contrast.blend s a x) (Contrast.blend s c x) ≤ Contrast.blend s b x ∧
    Contrast.blend s b x ≤ max (Contrast.blend s a x) (Contrast.blend s c x) := by
  have eq (r : Rat) : Contrast.blend s r x = r * (s-x) + x := by
    unfold Contrast.blend
    grind
  rw [eq,eq,eq,Rat.min_def,Rat.max_def]
  by_cases h : 0 ≤ s-x
  · have := Rat.mul_le_mul_of_nonneg_right ab h
    have := Rat.mul_le_mul_of_nonneg_right bc h
    grind
  · have h' : 0 ≤ x-s := by grind
    have := Rat.mul_le_mul_of_nonneg_right ab h'
    have := Rat.mul_le_mul_of_nonneg_right bc h'
    grind

/-- Apply layers in drawing order, from the background toward the viewer. -/
def composite (layers : List LightLayer) (scene : Rat) (t : Nat) :=
  layers.foldl (fun x l => Contrast.blend l.shade (l.fade.gain l.slot t * l.opacity) x) scene

theorem composite_valid (layers : List LightLayer) (scene : Rat) (t : Nat)
    (valid : 0 ≤ scene ∧ scene ≤ 1) :
    0 ≤ composite layers scene t ∧ composite layers scene t ≤ 1 := by
  induction layers generalizing scene with
  | nil => exact valid
  | cons l ls ih =>
    obtain ⟨lo,hi⟩ := l.fade.gain_bounds l.slot t
    obtain ⟨a,b⟩ := l.opacityValid
    obtain ⟨c,d⟩ := l.shadeValid
    have pos := Rat.mul_nonneg lo a
    have top := Rat.mul_le_mul_of_nonneg_right hi a
    rw [Rat.one_mul] at top
    have inv : 0 ≤ 1 - l.fade.gain l.slot t * l.opacity := by grind
    apply ih (Contrast.blend l.shade (l.fade.gain l.slot t * l.opacity) scene)
    have := Rat.mul_nonneg pos c
    have := Rat.mul_nonneg inv valid.1
    have := Rat.mul_le_mul_of_nonneg_left d pos
    have := Rat.mul_le_mul_of_nonneg_left valid.2 inv
    unfold Contrast.blend
    grind

private def applyRange (w : Window) (x : Bounds) (l : LightLayer) : Bounds :=
  let g := l.gainRange w
  let a := g.low * l.opacity
  let b := g.high * l.opacity
  ⟨min (Contrast.blend l.shade a x.low) (Contrast.blend l.shade b x.low),
   max (Contrast.blend l.shade a x.high) (Contrast.blend l.shade b x.high)⟩

private theorem applyRange_contains (w : Window) (t : Nat) (on : w.active t)
    {x : Bounds} {v : Rat} (h : x.contains v) (l : LightLayer) :
    (applyRange w x l).contains (Contrast.blend l.shade (l.fade.gain l.slot t * l.opacity) v) := by
  obtain ⟨a,b⟩ := l.gainRange_contains w t on
  have lo := Rat.mul_le_mul_of_nonneg_right a l.opacityValid.1
  have hi := Rat.mul_le_mul_of_nonneg_right b l.opacityValid.1
  have top := Rat.mul_le_mul_of_nonneg_right (l.fade.gain_bounds l.slot t).2 l.opacityValid.1
  have opacity := l.opacityValid.2
  rw [Rat.one_mul] at top
  have pos : 0 ≤ 1 - l.fade.gain l.slot t * l.opacity := by grind
  exact ⟨Rat.le_trans (blend_range lo hi).1
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left h.1 pos)),
    Rat.le_trans (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left h.2 pos))
      (blend_range lo hi).2⟩

/-- Enclose all samples over the window. A range may include unattained values. -/
def bounds (layers : List LightLayer) (scene : Rat) (w : Window) : Bounds :=
  layers.foldl (applyRange w) ⟨scene,scene⟩

theorem bounds_contains (layers : List LightLayer) (scene : Rat) (w : Window)
    (t : Nat) (on : w.active t) : (bounds layers scene w).contains (composite layers scene t) := by
  suffices ∀ x : Bounds, x.contains scene →
      (layers.foldl (applyRange w) x).contains (composite layers scene t) from
    this ⟨scene,scene⟩ ⟨Rat.le_refl,Rat.le_refl⟩
  induction layers generalizing scene with
  | nil => exact fun _ h => h
  | cons l ls ih =>
    intro x hx
    exact ih _ _ (applyRange_contains w t on hx l)

-- Intersect an increasing and a decreasing test so a whole window can be
-- accepted or discarded from its bounds alone.
private def classify (ls : List LightLayer) (scene : Rat) (up down : Rat → Bool) (w : Window) :=
  let b := bounds ls scene w
  if up b.low && down b.high then some true
  else if !up b.high || !down b.low then some false
  else none

private def pieces (ls : List LightLayer) (scene : Rat) (up down : Rat → Bool) :=
  Window.sampleRuns (fun t => let x := composite ls scene t; up x && down x)
    (classify ls scene up down)

private theorem pieces_iff (ls : List LightLayer) (scene : Rat) (up down : Rat → Bool)
    (inc : ∀ {x y}, x ≤ y → up x → up y) (dec : ∀ {x y}, x ≤ y → down y → down x)
    (w : Window) (t : Nat) :
    (∃ v ∈ pieces ls scene up down w, v.active t) ↔
      w.active t ∧ up (composite ls scene t) ∧ down (composite ls scene t) := by
  unfold pieces
  rw [(Window.sampleRuns_spec _ _ _ w).2 t]
  · simp
  · intro v b h u on
    obtain ⟨lo,hi⟩ := bounds_contains ls scene v u on
    simp only [classify] at h
    split at h
    · rename_i hit
      obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp hit
      simp [inc lo a,dec hi d,← Option.some.inj h]
    · split at h
      · rename_i miss
        rw [← Option.some.inj h]
        simp only [Bool.or_eq_true,Bool.not_eq_true'] at miss
        apply Bool.eq_false_iff.mpr
        intro both
        obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp both
        simp [inc hi a,dec lo d] at miss
      · contradiction

/-- Maximal runs strictly above the threshold within the observation window. -/
def above (layers : List LightLayer) (scene cap : Rat) (w : Window) :=
  pieces layers scene (fun x => cap < x) (fun _ => true) w

theorem above_iff (layers : List LightLayer) (scene cap : Rat) (w : Window) (t : Nat) :
    (∃ v ∈ above layers scene cap w, v.active t) ↔
      w.active t ∧ cap < composite layers scene t := by
  rw [above,pieces_iff]
  · simp
  · simp; intros; grind
  · simp

/-- Ticks when constant opaque ink fails over the composited scene.
Invalid luminances or a minimum below one flag the entire window. -/
def lowContrast (layers : List LightLayer) (scene ink minimum : Rat) (w : Window) :=
  if 0 ≤ scene ∧ scene ≤ 1 ∧ 0 ≤ ink ∧ ink ≤ 1 ∧ 1 ≤ minimum then
    if minimum = 1 then []
    else pieces layers scene
      (fun y => ink + 1/20 < minimum * (y + 1/20))
      (fun y => y + 1/20 < minimum * (ink + 1/20)) w
  else [w]

theorem lowContrast_iff (layers : List LightLayer) (scene ink minimum : Rat) (w : Window) (t : Nat) :
    (∃ v ∈ lowContrast layers scene ink minimum w, v.active t) ↔
      w.active t ∧ ¬ (0 ≤ scene ∧ scene ≤ 1 ∧ 0 ≤ ink ∧ ink ≤ 1 ∧ 1 ≤ minimum ∧
        minimum ≤ Contrast.ratio ink (composite layers scene t)) := by
  unfold lowContrast
  split
  · rename_i valid
    obtain ⟨a,b,c,d,e⟩ := valid
    have lo := (composite_valid layers scene t ⟨a,b⟩).1
    rw [Contrast.ratio_ge_either c lo e]
    split
    · rename_i eq; simp [eq,Rat.one_mul]; grind
    rw [pieces_iff]
    · simp only [decide_eq_true_eq]
      grind
    · intro x y le ok
      have := Rat.mul_le_mul_of_nonneg_left (c := minimum)
        (show x + 1/20 ≤ y + 1/20 by grind) (by grind)
      simp only [decide_eq_true_eq] at *
      grind
    · simp; intros; grind
  · simp; grind

section
variable (layers : List LightLayer) (scene ink minimum : Rat) (w : Window)

theorem lowContrast_separated :
    (lowContrast layers scene ink minimum w).Pairwise (fun a b => a.stop < b.start) := by
  unfold lowContrast
  split
  · split
    · simp
    · exact (Window.runs_spec _).1
  · simp

variable (valid : 0 ≤ scene ∧ scene ≤ 1 ∧ 0 ≤ ink ∧ ink ≤ 1 ∧ 1 ≤ minimum)
include valid

theorem lowContrastTicks_eq :
    Window.totalTicks (lowContrast layers scene ink minimum w) =
      ((List.range' w.start (w.stop-w.start)).filter fun t =>
        Contrast.ratio ink (composite layers scene t) < minimum).length := by
  apply Window.totalTicks_eq _ (lowContrast_separated ..)
  intro t
  obtain ⟨a,b,c,d,e⟩ := valid
  simp [lowContrast_iff,a,b,c,d,e,Rat.not_le]

theorem lowContrastContinuous_iff (need : Nat) :
    Window.continuous (lowContrast layers scene ink minimum w) need ↔
      ∃ start, ∀ t, start ≤ t → t < start+need →
        w.active t ∧ Contrast.ratio ink (composite layers scene t) < minimum := by
  obtain ⟨a,b,c,d,e⟩ := valid
  rw [Window.continuous_iff _ (lowContrast_separated ..)]
  simp [lowContrast_iff,a,b,c,d,e,Rat.not_le]

end

/-- Contrast of a fading foreground against the layers beneath it at a single tick.
Outside its slot the foreground has zero opacity. -/
def ratioAt (ink : LightLayer) (background : List LightLayer) (base : Rat) (t : Nat) :=
  let y := composite background base t
  Contrast.ratio (Contrast.blend ink.shade (ink.fade.gain ink.slot t * ink.opacity) y) y

private def classifyContrast (ink : LightLayer) (background : List LightLayer)
    (base target : Rat) (view : Window) : Option Bool :=
  let bg := bounds background base view
  match compareBounds (applyRange view bg ink) bg target with
  | .pass => some false
  | .uncertain => none
  | .fail | .invalid => some true

private theorem classifyContrast_sound (ink : LightLayer) (background : List LightLayer)
    (base target : Rat) (valid : 0 ≤ base ∧ base ≤ 1) (pos : 1 ≤ target) :
    ∀ w b, ink.classifyContrast background base target w = some b →
    ∀ t, w.active t → decide (ink.ratioAt background base t < target) = b := by
  intro w b h t on
  have bg := bounds_contains background base w t on
  have fg := applyRange_contains w t on bg ink
  have nonneg := (composite_valid (background ++ [ink]) base t valid).1
  simp only [composite,List.foldl_append,List.foldl_cons,List.foldl_nil] at nonneg
  change 0 ≤ Contrast.blend ink.shade (ink.fade.gain ink.slot t * ink.opacity)
    (composite background base t) at nonneg
  have ok := compareBounds_spec target nonneg
    (composite_valid background base t valid).1 fg bg
  simp only [classifyContrast] at h
  unfold ratioAt
  cases eq : compareBounds (applyRange w (bounds background base w) ink)
      (bounds background base w) target <;> rw [eq] at h ok <;> simp at h ok <;> grind

/-- Maximal runs below the contrast target. Invalid inputs flag the whole window. -/
def fadingGaps (ink : LightLayer) (background : List LightLayer) (base target : Rat)
    (view : Window) :=
  if 0 ≤ base ∧ base ≤ 1 ∧ 1 ≤ target then
    Window.sampleRuns (fun t => ink.ratioAt background base t < target)
      (ink.classifyContrast background base target) view
  else [view]

theorem fadingGaps_spec (ink : LightLayer) (background : List LightLayer) (base target : Rat)
    (view : Window) :
    let gaps := ink.fadingGaps background base target view
    gaps.Pairwise (fun a b => a.stop < b.start) ∧
      ∀ t, (∃ v ∈ gaps, v.active t) ↔ view.active t ∧
        ¬ (0 ≤ base ∧ base ≤ 1 ∧ 1 ≤ target ∧ target ≤ ink.ratioAt background base t) := by
  dsimp only [fadingGaps]
  split
  · rename_i valid
    obtain ⟨lo,hi,pos⟩ := valid
    simp only [lo,hi,pos,true_and,Rat.not_le]
    have sound := ink.classifyContrast_sound background base target ⟨lo,hi⟩ pos
    simpa only [decide_eq_true_eq] using Window.sampleRuns_spec _ _ sound view
  · simp; grind

/-- Maximal runs meeting the contrast target. Invalid inputs yield no runs. -/
def readableRuns (ink : LightLayer) (background : List LightLayer) (base target : Rat)
    (view : Window) :=
  if 0 ≤ base ∧ base ≤ 1 ∧ 1 ≤ target then
    Window.sampleRuns (fun t => target ≤ ink.ratioAt background base t)
      (fun w => (ink.classifyContrast background base target w).map (!·)) view
  else []

theorem readableRuns_spec (ink : LightLayer) (background : List LightLayer) (base target : Rat)
    (view : Window) :
    let runs := ink.readableRuns background base target view
    runs.Pairwise (fun a b => a.stop < b.start) ∧
      ∀ t, (∃ v ∈ runs, v.active t) ↔ view.active t ∧
        0 ≤ base ∧ base ≤ 1 ∧ 1 ≤ target ∧ target ≤ ink.ratioAt background base t := by
  dsimp only [readableRuns]
  split
  · rename_i valid
    obtain ⟨lo,hi,pos⟩ := valid
    have sound : ∀ w b, (ink.classifyContrast background base target w).map (!·) = some b →
        ∀ t, w.active t → decide (target ≤ ink.ratioAt background base t) = b := by
      intro w b h t on
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [← ink.classifyContrast_sound background base target ⟨lo,hi⟩ pos w v hv t on]
      apply Bool.eq_iff_iff.mpr
      simp [Rat.not_lt]
    simpa only [lo,hi,pos,true_and,decide_eq_true_eq] using Window.sampleRuns_spec _ _ sound view
  · simp; grind

variable (ink : LightLayer) (background : List LightLayer) (base target : Rat) (view : Window)
variable (valid : 0 ≤ base ∧ base ≤ 1 ∧ 1 ≤ target)
include valid

theorem fadingGapTicks_eq :
    Window.totalTicks (ink.fadingGaps background base target view) =
      ((List.range' view.start (view.stop-view.start)).filter fun t =>
        ink.ratioAt background base t < target).length := by
  obtain ⟨sep,mem⟩ := ink.fadingGaps_spec background base target view
  apply Window.totalTicks_eq _ sep
  obtain ⟨lo,hi,pos⟩ := valid
  intro t
  simp [mem,lo,hi,pos,Rat.not_le]

theorem fadingGapContinuous_iff (need : Nat) :
    Window.continuous (ink.fadingGaps background base target view) need ↔
      ∃ start, ∀ t, start ≤ t → t < start+need →
        view.active t ∧ ink.ratioAt background base t < target := by
  obtain ⟨sep,mem⟩ := ink.fadingGaps_spec background base target view
  obtain ⟨lo,hi,pos⟩ := valid
  rw [Window.continuous_iff _ sep]
  simp [mem,lo,hi,pos,Rat.not_le]

end LightLayer
end Gamelib
