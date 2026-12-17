import Gamelib.Core.NatRange

namespace GamelibTest.NatRange
open Gamelib

#guard NatRange.findSome? (fun n => some n) 9 0 == none
#guard NatRange.findSome? (fun n => if n ≥ 10 then some n else none) 8 2 == none
#guard NatRange.findSome? (fun n => if n ≥ 10 then some n else none) 8 3 == some 10
#guard NatRange.all (fun _ => false) 9 0
#guard NatRange.all (· < 11) 8 3 && !NatRange.all (· < 11) 8 4

#guard NatRange.find? (fun _ => true) 8 0 == none
#guard NatRange.findRev? (fun _ => true) 8 0 == none
#guard NatRange.find? (· == 11) 8 3 == none
#guard NatRange.findRev? (· == 7) 8 3 == none
#guard NatRange.find? (· == 10) 8 3 == some 10
#guard NatRange.findRev? (· == 8) 8 3 == some 8

-- Both scans stop after two tests even when the range cannot fit in memory.
#guard NatRange.find? (· == 9) 8 (10^40) == some 9
#guard NatRange.findRev? (· == 10^40 + 6) 8 (10^40) == some (10^40 + 6)

#guard (List.range 256).all fun mask =>
  let test := fun n => mask.testBit (n - 3)
  let xs := List.range' 3 8
  NatRange.find? test 3 8 == xs.find? test &&
    NatRange.findRev? test 3 8 == xs.findRev? test

-- Compare every vector of up to six entries over none, 0, 1 and 2.
private def compareCosts (costs : List (Option Nat)) : Bool :=
  [0,13,10^80].all fun start =>
    let cost := fun i => costs[i - start]?.join
    let candidates := (List.range' start costs.length).filterMap fun i =>
      (cost i).map fun n => (i,n)
    let expected := (candidates.mergeSort (fun a b => a.2 ≤ b.2)).head?.map Prod.fst
    NatRange.minCost? cost start costs.length == expected

private def vectors (costs : List (Option Nat)) : Nat → Bool
  | 0 => compareCosts costs
  | n+1 => compareCosts costs &&
    [none,some 0,some 1,some 2].all fun c => vectors (c :: costs) n

#guard vectors [] 6
#guard NatRange.minCost? (fun _ => some 0) 23 0 == none
#guard NatRange.minCost? (fun i => if i == 23 then none else some 1) 23 3 == some 24

-- The first zero ends an otherwise infeasible scan. The last case needs every entry.
#guard NatRange.minCost? (fun _ => some 0) (10^80) (10^80) == some (10^80)
#guard NatRange.minCost? (fun i => some (10 - i)) 7 (10^80) == some 10
#guard NatRange.minCost? (fun i => some (100001 - i)) 1 100000 == some 100000

end GamelibTest.NatRange
