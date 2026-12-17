import Gamelib.Simulation.Clock

open Gamelib.System

private def timers := (Clock.countdown.pair (Clock.byTick (· + 2) : Clock Nat)).pausable

#guard timers.advance (false,3,1) 0 == (false,3,1)
#guard timers.advance (false,3,1) 3 == (false,0,7)
#guard timers.advance (false,3,1) 5 == (false,0,11)
#guard timers.advance (true,3,1) 5 == (true,3,1)

example (s : Nat × Nat) (a b : Nat) :
    timers.advance (timers.advance (false,s) a) b = timers.advance (false,s) (a+b) :=
  timers.add _ _ _
