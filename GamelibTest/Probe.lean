import Gamelib.Interaction.Probe

namespace GamelibTest.Probe
open Gamelib

private def check := Probe.firstMismatch Nat.succ (fun k want actual => (k,want,actual))

#guard check [] == none
#guard check [(0,1),(0,1),(2,3)] == none
#guard check [(0,0)] == some (0,0,1)
#guard check [(1,2),(1,4),(1,2),(3,0)] == some (1,4,2)

-- Only observed values need equality, even when the inputs are functions.
#guard Probe.firstMismatch (fun f : Nat → Nat => f 0) (fun _ want got => (want,got))
  [(Nat.succ,1),(id,1)] == some (1,0)

end GamelibTest.Probe
