import Gamelib.Logic.Basic
import Gamelib.Logic.Specification
import Gamelib.Physics.Sweep
import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Feedback
import Gamelib.Presentation.Template
import Gamelib.Simulation.Equilibrium
import Gamelib.Simulation.Session
import Gamelib.Space.Clearance
import Gamelib.Tactic.Attr
import Gamelib.Time.Capacity
import Gamelib.Time.Clock
import Gamelib.Verification.Balance
import Gamelib.Verification.Cover
import Gamelib.Verification.Markov

attribute [game_simps] Gamelib.Inventory.add_iff Gamelib.Check.validate_iff Gamelib.Template.derive_build
  Gamelib.Motion.Frame.roundTrip Gamelib.Session.reconnect_iff
  Gamelib.Rate.compose_apply Gamelib.Budget.solvent_iff Gamelib.Growth.firstJump_iff

attribute [game_simps] Gamelib.Model.valid_iff Gamelib.Model.atom_iff
  Gamelib.Model.deadlocks_iff Gamelib.Lasso.strongFair_iff Gamelib.Contest.nash_iff
  Gamelib.Chain.invariantLaw_iff Gamelib.Cover.solve_iff Gamelib.Cover.exactFit_iff
  Gamelib.Cursor.resume_ticks

attribute [game_simps] Gamelib.Contest.balancedNash_iff Gamelib.Model.indexedValid_eq
  Gamelib.Lasso.followsIndexed_eq

attribute [game_simps] Gamelib.CuePlan.issues_iff Gamelib.Capacity.overloads_iff
  Gamelib.Specification.combine_iff Gamelib.Specification.on_iff Gamelib.Specification.ofChecks_iff
  Gamelib.Rulebook.audit_iff Gamelib.Rect.findSpace_iff

attribute [game_simps] Gamelib.Graph.accepts_iff Gamelib.Assembly.mount_iff
