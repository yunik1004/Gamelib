import Gamelib.Simulation.MetaDynamics

namespace GamelibTest.MetaDynamics
open Gamelib Gamelib.MetaDynamics

-- A rush earns a point against defense and loses one against another rush.
private def rush (player opponent : Bool) : Rat :=
  if player then (if opponent then -1 else 1) else 0

private def initial : Distribution Bool := ⟨[(true,2),(false,3)],by decide⟩
private def half : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
private def imitate := copyBetter rush (.certain true)
private def next := imitate.step initial

#guard score rush initial true == 1/5
#guard next.probability id == 16/25
#guard (imitate.advance initial 2).probability id == 256/625
#guard ((copyBetter rush half).step initial).probability id == 13/25
#guard ((copyBetter rush (.certain false)).step initial).probability id == 2/5
#guard (imitate.step half).probability id == 1/2

-- The gain against yesterday's opponents reverses against today's population.
#guard initial.expectation (score rush initial) == 2/25
#guard next.expectation (score rush initial) == 16/125
#guard next.expectation (score rush next) == -112/625

private def patch (favored : Bool) : MetaDynamics Bool :=
  copyBetter (fun a _ => if a == favored then 1 else 0) (.certain true)

#guard (schedule half [(patch true,1),(patch false,1)]).probability id == 9/16
#guard (schedule half [(patch false,1),(patch true,1)]).probability id == 7/16
#guard ((patch true).advance half 6).probability (!·) == 1 / 2^64
#guard
  let raw : Distribution Bool := ⟨[(false,0),(true,1),(true,2)],by decide⟩
  (schedule raw [(imitate,0)]).entries == raw.entries &&
    (imitate.step raw).entries == [(true,1)]

example (n : Nat) : imitate.advance half n = half := by
  apply advance_stable
  exact Distribution.mk.injEq _ _ _ _ |>.mpr (by decide +kernel)

end GamelibTest.MetaDynamics
