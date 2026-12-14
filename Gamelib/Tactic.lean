import Gamelib.Simulation.Strategy
import Gamelib.Verification.Markov
import Gamelib.Verification.Cover
import Gamelib.Time.Clock
import Gamelib.Tactic.Attr
import Gamelib.Simulation.Session
import Gamelib.Presentation.Template
import Gamelib.Physics.Sweep
import Gamelib.Verification.Balance

attribute [game_simps] Gamelib.Inventory.add_iff Gamelib.Check.validate_iff Gamelib.Template.derive_build
  Gamelib.Motion.Frame.roundTrip Gamelib.Session.reconnect_iff
  Gamelib.Rate.compose_apply Gamelib.Budget.solvent_iff Gamelib.Growth.firstJump_iff

attribute [game_simps] Gamelib.Model.valid_iff Gamelib.Model.atom_iff
  Gamelib.Model.deadlocks_iff Gamelib.Lasso.strongFair_iff Gamelib.Contest.nash_iff
  Gamelib.Chain.invariantLaw_iff Gamelib.Cover.solve_iff Gamelib.Cover.exactFit_iff
  Gamelib.Cursor.resume_ticks
