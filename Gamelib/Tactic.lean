import Gamelib.Tactic.Attr
import Gamelib.Simulation.Session
import Gamelib.Presentation.Template
import Gamelib.Physics.Sweep
import Gamelib.Verification.Balance

attribute [game_simps] Gamelib.Inventory.add_iff Gamelib.Check.validate_iff Gamelib.Template.derive_build
  Gamelib.Motion.Frame.roundTrip Gamelib.Session.reconnect_iff
  Gamelib.Rate.compose_apply Gamelib.Budget.solvent_iff Gamelib.Growth.firstJump_iff
