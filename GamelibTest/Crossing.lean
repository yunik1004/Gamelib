import Gamelib.Space.Crossing

namespace GamelibTest.Crossing
open Gamelib

#guard Crossing.reach.fraction? (-2) 0 == some 1
#guard Crossing.exceed.fraction? (-2) 0 == none
#guard Crossing.reach.fraction? 0 2 == none
#guard Crossing.exceed.fraction? 0 2 == some 0
#guard Crossing.reach.fraction? 0 0 == none
#guard Crossing.exceed.fraction? 0 0 == none
#guard Crossing.reach.fraction? 2 (-1) == none
#guard Crossing.exceed.fraction? 2 (-1) == none
#guard Crossing.reach.fraction? (-1/3) (1/2) == some (2/5)
#guard Crossing.exceed.fraction? (-1/3) (1/2) == some (2/5)

private def triggers : List (Gamelib.Crossing.Trigger String) :=
  [⟨"end",-1,0,0⟩,⟨"late",-1,1,2⟩,⟨"second",-2,2,1⟩,
   ⟨"early",-1,3,9⟩,⟨"reverse",1,-1,0⟩,⟨"first",-1,1,0⟩,
   ⟨"third",-1,1,1⟩,⟨"third",-1,1,1⟩,⟨"start",0,1,0⟩]

private def middle : Timeline Rat String :=
  [⟨1/4,"early"⟩,⟨1/2,"first"⟩,⟨1/2,"second"⟩,⟨1/2,"third"⟩,⟨1/2,"third"⟩,⟨1/2,"late"⟩]

#guard Crossing.reach.sweep triggers == middle ++ [⟨1,"end"⟩]
#guard Crossing.exceed.sweep triggers == ⟨0,"start"⟩ :: middle
#guard Crossing.exceed.sweep triggers (some 0) == []
#guard Crossing.reach.sweep triggers (some (1/2)) == [⟨1/4,"early"⟩]
#guard Crossing.reach.sweep triggers (some 1) == middle
#guard Crossing.reach.sweep triggers (some 2) == middle ++ [⟨1,"end"⟩]

-- Convert both partial times back to the original clock. A crossing at the
-- split must belong to exactly one side, even when it lies on an endpoint.
private def splitStep (mode : Gamelib.Crossing) (a b cut : Rat) :=
  let mid := a + cut * (b-a)
  let left := (mode.fraction? a mid).map (cut * ·)
  let right := (mode.fraction? mid b).map (fun u => cut + (1-cut) * u)
  left.toList ++ right.toList == (mode.fraction? a b).toList

private def samples : List Rat := [-2,-1,-1/3,0,1/3,1,2]
#guard [Crossing.reach,Crossing.exceed].all fun mode =>
  samples.all fun a => samples.all fun b =>
    [0,1/4,1/2,3/4,1].all (splitStep mode a b)

-- Construct distances from the intended time bin and enumerate bins directly.
private def many (n : Nat) :=
  let ids := (List.range n).reverse
  let rows : List (Gamelib.Crossing.Trigger Nat) := ids.map fun i =>
    let bin : Rat := (i % 7 : Nat)
    ⟨i,-bin,6-bin,(i/7)%3⟩
  let expected : Timeline Rat Nat := (List.range 7).flatMap fun (bin : Nat) =>
    (List.range 3).flatMap fun priority =>
      ids.filterMap fun i =>
        if i % 7 == bin && (i/7)%3 == priority then some ⟨(bin : Rat)/6,i⟩ else none
  Crossing.reach.sweep rows == expected.filter (fun row => row.atTime > 0) &&
    Crossing.exceed.sweep rows == expected.filter (fun row => row.atTime < 1)

#guard many 4096

end GamelibTest.Crossing
