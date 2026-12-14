import Gamelib

namespace GamelibTest
open Gamelib

private def chain : Progress Nat :=
  ⟨[0,1,2], fun n => [n,n-1], (· == 0), id⟩

example : chain.SoftlockFree 2 :=
  chain.safe (chain.checked (by decide)) (by decide)

#guard ({chain with next := fun n => [n]} : Progress Nat).faults == [1,2]
#guard ({chain with states := [0,2]} : Progress Nat).faults == [2]
#guard (allocations (fun _ : Nat => [1,1,2]) [0,1]).length == 2
#guard (allocations (fun _ : Nat => [1,2]) [0,1,2]).isEmpty

end GamelibTest
