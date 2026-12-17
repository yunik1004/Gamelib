import Gamelib.Space.Rect

/-! Compare unrounded screen rectangles in rational pixel coordinates. -/

namespace Gamelib.CameraRig

/-- Unrounded screen edges in pixels. Offscreen coordinates may be negative. -/
structure ScreenBox where
  left : Rat
  top : Rat
  right : Rat
  bottom : Rat
  deriving Repr, DecidableEq

def ScreenBox.ofRect (r : Rect) : ScreenBox :=
  ⟨r.x,r.y,r.x+r.width,r.y+r.height⟩

/-- Positive intersection area excludes empty rectangles and edge contact. -/
def ScreenBox.Overlaps (a b : ScreenBox) : Prop :=
  max a.left b.left < min a.right b.right ∧ max a.top b.top < min a.bottom b.bottom

end Gamelib.CameraRig
