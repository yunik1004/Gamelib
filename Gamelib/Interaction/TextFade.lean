import Gamelib.Core.Foundation.Checks
import Gamelib.Interaction.Contrast.Basic
import Gamelib.Interaction.Interface
import Gamelib.Time.Fade.Thresholds

namespace Gamelib

/-- The display includes the fade. The required window specifies exactly
when the text must meet its contrast target. Both windows exclude stop. -/
structure TextFade where
  contrast : Contrast
  display : Window
  required : Window
  fade : Fade := {}
  deriving Repr

namespace TextFade
variable (f : TextFade)

/-- Compute the entire readable interval without sampling each tick. -/
def readableWindow : Option Window := do
  let level ← f.contrast.minimumInkOpacity
  let first := f.display.start + f.fade.riseTicks f.display level
  let count := f.fade.gainTicks f.display level (f.display.stop - f.display.start)
  if h : 0 < count then some ⟨first,first+count,by omega⟩ else none

theorem readableWindow_iff (tick : Nat) :
    f.readableWindow.any (·.active tick) ↔
      f.display.active tick ∧ f.contrast.inkPasses (f.fade.gain f.display tick) := by
  rw [Contrast.minimumInkOpacity_spec]
  cases level : f.contrast.minimumInkOpacity with
  | none => simp [readableWindow,level]
  | some a =>
    have top := (f.fade.gain_bounds f.display tick).2
    have span := f.fade.gainTicks_iff f.display a (f.display.stop - f.display.start) tick
    have ordered := f.display.ordered
    simp [Window.active] at span
    simp [readableWindow,level,Window.active,top]
    have eq : f.display.start + (f.display.stop - f.display.start) = f.display.stop := by omega
    rw [eq] at span
    split <;> simp <;> grind

/-- The first required tick outside the readable interval. -/
def firstMiss : Option Nat :=
  match f.readableWindow with
  | none => some f.required.start
  | some w =>
    if f.required.start < w.start || w.stop ≤ f.required.start then some f.required.start
    else if w.stop < f.required.stop then some w.stop else none

theorem firstMiss_iff (tick : Nat) :
    f.firstMiss = some tick ↔
      f.required.active tick ∧ ¬(f.display.active tick ∧
        f.contrast.inkPasses (f.fade.gain f.display tick)) ∧
      ∀ t, f.required.active t → t < tick →
        f.display.active t ∧ f.contrast.inkPasses (f.fade.gain f.display t) := by
  simp only [← f.readableWindow_iff]
  have needed := f.required.ordered
  cases h : f.readableWindow with
  | none =>
    simp [firstMiss,h,Window.active]
    constructor
    · grind
    · rintro ⟨_,prev⟩
      have := prev _ (Nat.le_refl _) needed
      omega
  | some w =>
    have ordered := w.ordered
    simp [firstMiss,h,Window.active]
    constructor
    · split <;> grind
    · rintro ⟨_,_,prev⟩
      have start := prev _ (Nat.le_refl _) needed
      have stop := prev w.stop
      split <;> grind

theorem firstMiss_none :
    f.firstMiss = none ↔ ∀ t, f.required.active t →
      f.display.active t ∧ f.contrast.inkPasses (f.fade.gain f.display t) := by
  simp only [← f.readableWindow_iff]
  have needed := f.required.ordered
  cases h : f.readableWindow with
  | none =>
    simp [firstMiss,h,Window.active]
    exact ⟨_,Nat.le_refl _,needed⟩
  | some w =>
    simp [firstMiss,h,Window.active]
    constructor
    · split <;> grind
    · intro all
      have start := all _ (Nat.le_refl _) needed
      have last := all (f.required.stop - 1) (by omega) (by omega)
      split <;> grind

end TextFade

inductive TextFadeIssue (I : Type) where
  | missing (widget : I)
  | invalid (widget : I)
  | outside (widget : I) (tick : Nat)
  | unattainable (widget : I) (tick : Nat)
  | low (widget : I) (tick : Nat) (actual required : Rat)
  deriving Repr, DecidableEq

namespace Panel
variable {I C K A : Type} (p : Panel I C K A) (style : C → I → Option TextFade)

private def fadeIssue (ctx : C) (w : Widget I C K A) : Option (TextFadeIssue I) :=
  match style ctx w.id with
  | none => some (.missing w.id)
  | some f =>
    if !f.contrast.valid then some (.invalid w.id) else
    f.firstMiss.map fun t =>
      if !f.display.active t then .outside w.id t else
      match f.contrast.minimumInkOpacity with
      | none => .unattainable w.id t
      | some least => .low w.id t (f.fade.gain f.display t) least

/-- Report the first missed tick per visible widget in declaration order.
Disabled widgets are still visible. -/
def fadeIssues (ctx : C) := (p.shown ctx).filterMap (fadeIssue style ctx)

def readableFades : Check C :=
  ⟨"visible text fade contrast",fun ctx => (p.fadeIssues style ctx).isEmpty⟩

theorem readableFades_iff (ctx : C) :
    (p.readableFades style).test ctx ↔
      ∀ w ∈ p.shown ctx, ∃ f, style ctx w.id = some f ∧
        ∀ t, f.required.active t → f.display.active t ∧
          f.contrast.inkPasses (f.fade.gain f.display t) := by
  have single (w : Widget I C K A) : fadeIssue style ctx w = none ↔
      ∃ f, style ctx w.id = some f ∧ f.firstMiss = none := by
    cases h : style ctx w.id with
    | none => simp [fadeIssue,h]
    | some f =>
      by_cases ok : f.contrast.valid
      · simp [fadeIssue,h,ok]
      · have bad : f.firstMiss ≠ none := by
          intro clear
          have start : f.required.active f.required.start := by
            simp [Window.active,f.required.ordered]
          exact ok ((f.contrast.inkPasses_iff _).mp ((f.firstMiss_none.mp clear _ start).2)).1
        simp [fadeIssue,h,ok,bad]
  simp [readableFades,fadeIssues,List.filterMap_eq_nil_iff,single,TextFade.firstMiss_none]

end Panel
end Gamelib
