import Gamelib.Time.BoundedRate.Basic

open Gamelib

private def energy : Tuning := ⟨"energy","points",0,3,5⟩
private def initial := energy.initialLevel (by decide)

#guard (initial.advance (2/3) 4).val == 5
#guard (initial.advance (-2) 2).val == 0
#guard initial.waitFor (2/3) (.atLeast 5) == some 3
#guard initial.waitFor (-2) (.atMost 0) == some 2
#guard initial.waitFor (-2) (.atLeast 3) == some 0
#guard initial.waitFor 0 (.atLeast 4) == none
#guard initial.waitFor 1 (.atLeast 6) == none
#guard initial.waitFor (-1) (.atMost (-1)) == none

example (p : Tuning) (s : p.Level) (r : Rat) (q : Tuning.Threshold) (bound : Nat) :
    (s.waitFor r q).any (· ≤ bound) ↔ ∃ d ≤ bound, q.met (s.advance r d).val :=
  (s.waitFor_spec r q).by_deadline bound
