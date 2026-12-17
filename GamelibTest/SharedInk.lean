import Gamelib.Interaction.Contrast.Shared

namespace GamelibTest.SharedInk
open Gamelib

#guard Contrast.sharedInk? [] 1 == some 0
#guard Contrast.sharedInk? [] 100 == some 0
#guard Contrast.sharedInk? [] (9/10) == none
#guard Contrast.sharedInk? [(0,1)] 1 == some 0
#guard Contrast.sharedInk? [(0,1)] (101/100) == none
#guard Contrast.sharedInk? [(1,0)] 1 == none
#guard Contrast.sharedInk? [(-1/10,0)] 1 == none
#guard Contrast.sharedInk? [(1,11/10)] 1 == none
#guard Contrast.sharedInk? [(0,0)] 21 == some 1
#guard Contrast.sharedInk? [(0,0)] (2101/100) == none
#guard Contrast.sharedInk? [(1,1)] 21 == some 0
#guard Contrast.sharedInk? [(1,1),(0,0)] (9/2) == some (7/40)
#guard Contrast.sharedInk? [(1,1),(0,0)] 5 == none
#guard Contrast.sharedInk? [(0,1/100),(3/4,1)] 3 == some (13/100)
#guard Contrast.sharedInk? [(3/4,1),(0,1/100),(0,1/100)] 3 == some (13/100)

-- With endpoints in twentieths and an integer ratio, every jump lands
-- on a twentieth. Check all grid points with integer arithmetic.
private def ticks := List.range 21
private def intervals :=
  [0,5,10,15,20].flatMap fun a =>
    ([0,5,10,15,20].filter (a ≤ ·)).map fun b => (a,b)

private def value (n : Nat) : Rat := (n : Rat) / 20

private def compare (ranges : List (Nat × Nat)) (ratio : Nat) :=
  let backgrounds := ticks.filter fun b => ranges.any fun (l,h) => l ≤ b && b ≤ h
  let first := ticks.find? fun x => backgrounds.all fun b =>
    ratio * (min x b + 1) ≤ max x b + 1
  Contrast.sharedInk? (ranges.map fun (l,h) => (value l,value h)) ratio == first.map value

#guard intervals.all fun a => intervals.all fun b =>
  [1,2,3,4,5,7,21].all fun r => compare [a,b] r

end GamelibTest.SharedInk
