import Gamelib.Space.Basic
import Gamelib.Interaction.Basic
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
    (p.shown ctx).reverse.find? fun w => w.frame.contains point
  else none

def forGesture (accept : I → Bool) : Panel I C K A :=
  { p with widgets := p.widgets.filter fun w => accept w.id }

def binding : Binding C (Input Unit K Point2) A where
  resolve ctx input := do
    let widget ← p.top ctx input.value
    guard (widget.enabled ctx)
    widget.handle input.control input.value

def conflicts (ctx : C) : List (I × I) :=
  let ws := p.shown ctx
  ws.zipIdx.flatMap fun (w,i) =>
    (ws.drop (i+1)).filterMap fun other =>
      if w.frame.overlaps other.frame then some (w.id,other.id) else none

def valid [DecidableEq I] : Bool :=
  (p.widgets.map Widget.id).Nodup && p.widgets.all fun w => p.viewport.fits w.frame

end Panel
end Gamelib

namespace Gamelib.Panel

/-- Report visible, enabled targets below either minimum dimension. -/
def smallTargets {I C K A : Type} (p : Panel I C K A) (ctx : C) (minimum : Point2) :=
  ((p.shown ctx).filter fun w =>
    w.enabled ctx && (w.frame.width < minimum.1 || w.frame.height < minimum.2)).map Widget.id

end Gamelib.Panel
