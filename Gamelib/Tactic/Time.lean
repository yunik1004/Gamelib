import Gamelib.Tactic.Attr
import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Clock

/-! Clock resumption and capacity overloads. -/

attribute [game_simps]
  Gamelib.Cursor.resume_ticks
  Gamelib.Capacity.overloads_iff
