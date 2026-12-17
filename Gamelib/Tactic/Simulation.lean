import Gamelib.Simulation.Equilibrium
import Gamelib.Simulation.Session
import Gamelib.Simulation.Strategy
import Gamelib.Tactic.Attr

/-! Session reconnection and equilibrium conditions. -/

attribute [game_simps]
  Gamelib.Session.reconnect_iff
  Gamelib.Contest.nash_iff
  Gamelib.Contest.balancedNash_iff
