import Gamelib.Space.Rect
import Gamelib.Interaction.Controls

namespace Gamelib

structure Widget (Id Context Control Action : Type) where
  id : Id
  frame : Rect
  visible : Context → Bool := fun _ => true
  enabled : Context → Bool := fun _ => true
  handle : Control → Point2 → Option Action

structure Panel (Id Context Control Action : Type) where
  viewport : Rect
  widgets : List (Widget Id Context Control Action)

namespace Panel
variable {I C K A : Type} (p : Panel I C K A)

def shown (ctx : C) := p.widgets.filter fun w => w.visible ctx
def focusOrder (ctx : C) :=
  ((p.shown ctx).filter fun w => w.enabled ctx).map Widget.id

/-- Later widgets appear above earlier ones. Disabled widgets block input to lower layers. -/
def top (ctx : C) (point : Point2) :=
  if p.viewport.contains point then
    p.widgets.findRev? fun w => w.visible ctx && w.frame.contains point
  else none

/-- A disabled front widget blocks widgets behind it. -/
def hit (ctx : C) (point : Point2) : Option I := do
  let w ← p.top ctx point
  guard (w.enabled ctx)
  return w.id

/-- Every successful hit names a focus candidate, even on a clipped panel. -/
theorem hit_mem_focusOrder (ctx : C) {pt : Point2} {id : I}
    (found : p.hit ctx pt = some id) : id ∈ p.focusOrder ctx := by
  unfold hit top at found
  split at found
  · rw [List.findRev?_eq_find?_reverse] at found
    cases e : p.widgets.reverse.find? (fun w => w.visible ctx && w.frame.contains pt) with
    | none => simp [e] at found
    | some w =>
      have mem := List.mem_of_find?_eq_some e
      have both := List.find?_some e
      have vis := (Bool.and_eq_true_iff.mp both).1
      cases on : w.enabled ctx <;> simp [e,on,guard,failure,pure] at found
      exact List.mem_map.mpr ⟨w,by simp [shown,vis,on,List.mem_reverse.mp mem],found⟩
  · contradiction

def forGesture (accept : I → Bool) : Panel I C K A :=
  { p with widgets := p.widgets.filter fun w => accept w.id }

def binding : Binding C (Input Unit K Point2) A where
  resolve ctx input := do
    let widget ← p.top ctx input.value
    guard (widget.enabled ctx)
    widget.handle input.control input.value

/-- Restrict pointer input to a parent rectangle in the same coordinate system.
Keep widget frames, handlers and focus order. A partially clipped frame can
fail the full-containment check in `Panel.valid`. -/
def clip (parent : Rect) : Panel I C K A :=
  {p with viewport := p.viewport.intersection parent}

theorem clip_focusOrder (parent : Rect) (ctx : C) :
    (p.clip parent).focusOrder ctx = p.focusOrder ctx := rfl

theorem clip_top (parent : Rect) (ctx : C) (pt : Point2) :
    (p.clip parent).top ctx pt = if parent.contains pt then p.top ctx pt else none := by
  simp only [clip,top,Rect.intersection_contains]
  by_cases inside : parent.contains pt <;> simp [inside]

theorem clip_hit (parent : Rect) (ctx : C) (pt : Point2) :
    (p.clip parent).hit ctx pt = if parent.contains pt then p.hit ctx pt else none := by
  simp only [hit,clip_top]
  split <;> rfl

theorem clip_resolve (parent : Rect) (ctx : C) (i : Input Unit K Point2) :
    (p.clip parent).binding.resolve ctx i =
      if parent.contains i.value then p.binding.resolve ctx i else none := by
  simp only [binding,clip_top]
  split <;> rfl

def conflicts (ctx : C) : List (I × I) :=
  let ws := p.shown ctx
  ws.zipIdx.flatMap fun (w,i) =>
    (ws.drop (i+1)).filterMap fun other =>
      if w.frame.overlaps other.frame then some (w.id,other.id) else none

def valid [DecidableEq I] : Bool :=
  (p.widgets.map Widget.id).Nodup && p.widgets.all fun w => p.viewport.fits w.frame

/-- Report visible, enabled targets below either minimum dimension. -/
def smallTargets (ctx : C) (minimum : Point2) :=
  ((p.shown ctx).filter fun w =>
    w.enabled ctx && (w.frame.width < minimum.1 || w.frame.height < minimum.2)).map Widget.id

end Panel
end Gamelib
