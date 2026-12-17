import Gamelib.Physics.Frame
import Gamelib.Space.Clearance.Free
import Gamelib.Tactic.Attr

/-! Coordinate round trips and rectangle placement. -/

attribute [game_simps]
  Gamelib.Motion.Frame.roundTrip
  Gamelib.Motion.Frame.world_localPoint
  Gamelib.Rect.findSpace_iff
