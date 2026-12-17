import Gamelib.Core.Ramp
import Gamelib.Interaction.Contrast.Basic
import Gamelib.Interaction.Layout.Frame
import Gamelib.Space.Interpolation.Geometry

/-! Select layouts by viewport size and interpolate screen edges and opacity together. -/

namespace Gamelib

/-- Both dimensions use inclusive pixel thresholds. List more specific rules first. -/
structure Breakpoint (A : Type) where
  minWidth : Nat := 0
  minHeight : Nat := 0
  value : A
  deriving DecidableEq, Repr

namespace Breakpoint
variable {A : Type}

def applies (rule : Breakpoint A) (viewport : Rect) : Bool :=
  rule.minWidth ≤ viewport.width && rule.minHeight ≤ viewport.height

/-- Select the first match in declaration order. A final rule with both minima
zero supplies a fallback. Pass the inset rectangle to use safe dimensions. -/
def select? (rules : List (Breakpoint A)) (viewport : Rect) : Option A :=
  (rules.find? (·.applies viewport)).map (·.value)

theorem select?_iff (rules : List (Breakpoint A)) (viewport : Rect) (a : A) :
    select? rules viewport = some a ↔ ∃ rule, (rule.applies viewport ∧
      ∃ pre post, rules = pre ++ rule :: post ∧ ∀ r ∈ pre, !r.applies viewport) ∧
      rule.value = a := by
  simp only [select?, Option.map_eq_some_iff, List.find?_eq_some_iff_append]

/-- Place the selected frame. If it does not fit, fail without trying later rules. -/
def place (rules : List (Breakpoint FrameSpec)) (viewport : Rect) : Option Rect :=
  (select? rules viewport).bind (·.place viewport)

theorem place_fits {rules : List (Breakpoint FrameSpec)} {viewport frame : Rect}
    (h : place rules viewport = some frame) : viewport.fits frame := by
  obtain ⟨spec, _, placed⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨inner, inset, fit⟩ := spec.place_fits placed
  have outer := Rect.inset_fits inset
  simp [Rect.fits] at fit outer ⊢
  omega

end Breakpoint

/-- Screen edges in rational pixels and opacity in [0,1]. An interrupted
transition can start from the current sample without rounding the edges. -/
structure VisualState where
  frame : CameraRig.ScreenBox
  opacity : Rat := 1
  valid : 0 ≤ opacity ∧ opacity ≤ 1 := by decide +kernel
  deriving Repr, DecidableEq

namespace VisualState

private theorem blend_bounds (a b : VisualState) {t : Rat} (h : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ Contrast.blend b.opacity t a.opacity ∧ Contrast.blend b.opacity t a.opacity ≤ 1 := by
  have pos : 0 ≤ 1 - t := by grind
  have lo := Rat.mul_nonneg h.1 b.valid.1
  have hi := Rat.mul_nonneg pos a.valid.1
  have left := Rat.mul_le_mul_of_nonneg_left b.valid.2 h.1
  have right := Rat.mul_le_mul_of_nonneg_left a.valid.2 pos
  unfold Contrast.blend
  grind

/-- Linearly interpolate all edges and opacity on the same clock. Return the
target at and after the final tick, including tick zero for instant changes. -/
def transition (start finish : VisualState) (duration elapsed : Nat) : VisualState :=
  if duration = 0 then finish else
    let t := Ramp.fraction duration elapsed
    ⟨(CameraRig.Tween.mk start.frame finish.frame).sample t,
      Contrast.blend finish.opacity t start.opacity,
      blend_bounds start finish (Ramp.fraction_bounds duration elapsed)⟩

theorem transition_start (start finish : VisualState) {duration : Nat} (pos : 0 < duration) :
    start.transition finish duration 0 = start := by
  simp [transition,Nat.ne_of_gt pos,Contrast.blend,(show (1 : Rat) - 0 = 1 by grind),Rat.zero_add]

theorem transition_finish (start finish : VisualState) {duration elapsed : Nat}
    (done : duration ≤ elapsed) : start.transition finish duration elapsed = finish := by
  by_cases h : duration = 0
  · simp [transition,h]
  simp [transition,h,Ramp.fraction_of_le (Nat.pos_of_ne_zero h) done,Contrast.blend,Rat.sub_self,Rat.add_zero]

end VisualState
end Gamelib
