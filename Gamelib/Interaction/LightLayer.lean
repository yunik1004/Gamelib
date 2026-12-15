import Gamelib.Interaction.SRGB
import Gamelib.Time.Fade
import Gamelib.Time.Runs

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

private def pieces (ls : List LightLayer) (scene cap : Rat) (w : Window) : List Window :=
  let b := bounds ls scene w
  if cap < b.low then [w]
  else if b.high ≤ cap then []
  else if h : w.start+1 < w.stop then
    let m := (w.start+w.stop)/2
    pieces ls scene cap ⟨w.start,m,by omega⟩ ++ pieces ls scene cap ⟨m,w.stop,by omega⟩
  else if cap < composite ls scene w.start then [w] else []
termination_by w.stop - w.start
decreasing_by all_goals omega

private theorem pieces_iff (ls : List LightLayer) (scene cap : Rat) (w : Window) (t : Nat) :
    (∃ v ∈ pieces ls scene cap w, v.active t) ↔ w.active t ∧ cap < composite ls scene t := by
  rw [pieces]
  dsimp only
  split
  · simp only [List.mem_singleton,exists_eq_left]
    refine ⟨fun on => ⟨on,?_⟩,And.left⟩
    have := (bounds_contains ls scene w t on).1
    grind
  split
  · simp only [List.not_mem_nil,false_and,exists_false,false_iff]
    rintro ⟨on,gt⟩
    have := (bounds_contains ls scene w t on).2
    grind
  split
  · simp only [List.mem_append,or_and_right,exists_or]
    rw [pieces_iff,pieces_iff]
    simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
    grind
  · have eq (on : w.active t) : t = w.start := by simp [Window.active] at on; omega
    split
    · simp only [List.mem_singleton,exists_eq_left]
      exact ⟨fun on => ⟨on,by rw [eq on]; assumption⟩,And.left⟩
    · simp only [List.not_mem_nil,false_and,exists_false,false_iff]
      rintro ⟨on,gt⟩
      rw [eq on] at gt
      contradiction
termination_by w.stop - w.start
decreasing_by all_goals omega

/-- Maximal runs strictly above the threshold within the observation window. -/
def above (layers : List LightLayer) (scene cap : Rat) (w : Window) :=
  Window.runs (pieces layers scene cap w)

theorem above_iff (layers : List LightLayer) (scene cap : Rat) (w : Window) (t : Nat) :
    (∃ v ∈ above layers scene cap w, v.active t) ↔
      w.active t ∧ cap < composite layers scene t :=
  ((Window.runs_spec _).2 t).trans (pieces_iff layers scene cap w t)

end LightLayer
end Gamelib
