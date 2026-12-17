import Gamelib.Core.Checked
import Gamelib.Core.Budget
import Gamelib.Core.Rate
import Gamelib.Tactic.Attr

/-! Inventory limits, validation, rate composition and budget solvency. -/

attribute [game_simps]
  Gamelib.Inventory.add_iff
  Gamelib.Check.validate_iff
  Gamelib.Rate.compose_apply
  Gamelib.Budget.solvent_iff
