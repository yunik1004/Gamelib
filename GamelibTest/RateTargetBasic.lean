import Gamelib.Time.RateTarget.Basic

open Gamelib.Capacity

#guard delay? (2/3) 1 == some 2
#guard delay? (2/3) 2 == some 3
#guard delay? (-1) 0 == some 0
#guard delay? 0 1 == none
#guard delay? (-1) 1 == none

example (r goal : Rat) (bound : Nat) :
    (delay? r goal).any (· ≤ bound) ↔ ∃ d ≤ bound, goal ≤ (d : Rat) * r :=
  (delay_spec r goal).by_deadline bound
