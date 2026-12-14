import Gamelib.Core.FirstHit

namespace GamelibTest.FirstHit
open Gamelib

private def quarter : Distribution String :=
  ⟨[("map",1),("key",1),("map",2),("key",0)],by decide⟩
private def half : Distribution String := ⟨[("key",1),("coin",1)],by decide⟩
private def certain : Distribution String := ⟨[("key",1),("coin",0)],by decide⟩
private def key (s : String) := s == "key"
private def schedule := [quarter,half,certain]

#guard (FirstHit.draw key []).entries == [(none,1)]
#guard FirstHit.guarantee key [] == none
#guard FirstHit.expectedAttempts key [] == 0
#guard (FirstHit.draw key schedule).entries == [(some 1,2),(some 2,3),(some 3,3),(none,0)]
#guard FirstHit.probabilityBy key schedule 0 == 0
#guard FirstHit.probabilityBy key schedule 1 == 1/4
#guard FirstHit.probabilityBy key schedule 2 == 5/8
#guard FirstHit.probabilityBy key schedule 3 == 1
#guard FirstHit.probabilityBy key schedule 100 == 1
#guard FirstHit.expectedAttempts key schedule == 17/8
#guard FirstHit.guarantee key schedule == some 3
#guard FirstHit.guarantee key [quarter,half] == none
#guard FirstHit.expectedAttempts key [quarter,half] == 7/4
#guard (FirstHit.draw key [quarter,half]).probability Option.isNone == 3/8
#guard FirstHit.guarantee key (schedule.drop 1) == some 2
#guard FirstHit.guarantee key [certain,quarter,certain] == some 1
#guard (FirstHit.draw key [certain,quarter]).entries == [(some 1,4),(some 2,0),(none,0)]
#guard FirstHit.probabilityBy key (List.replicate 1000 half) 1000 ==
  (((2^1000-1 : Nat) : Rat) / 2^1000)

#guard FirstHit.firstAtLeast key [] 0 == some 0
#guard FirstHit.firstAbove key [] 0 == none
#guard FirstHit.firstAbove key [] (-1/4) == some 0
#guard FirstHit.firstAtLeast key schedule (5/8) == some 2
#guard FirstHit.firstAbove key schedule (5/8) == some 3
#guard FirstHit.firstAtLeast key schedule 1 == some 3
#guard FirstHit.firstAbove key schedule 1 == none
#guard FirstHit.firstAtLeast key schedule (11/10) == none
#guard FirstHit.firstAtLeast key [quarter,half] (9/10) == none
#guard FirstHit.firstAbove key [quarter,.certain "map",half] (1/4) == some 3
#guard FirstHit.firstAtLeast key [quarter,.certain "map",half] (1/4) == some 1
#guard FirstHit.firstAtLeast key (List.replicate 1000 half) (1 - 1/2^1000) == some 1000
#guard FirstHit.firstAbove key (List.replicate 1000 half) (1 - 1/2^1000) == none

-- Enumerate every ticket tuple, including tickets after a hit.
private def enumerate : List (Distribution Bool) → List (Option Nat)
  | [] => [none]
  | d :: ds =>
    let tail := enumerate ds
    d.entries.flatMap fun (ok,n) =>
      (List.replicate n ok).flatMap fun b =>
        tail.map fun t => if b then some 1 else t.map (·+1)

private def tables : List (Distribution Bool) :=
  [.certain true,.certain false,⟨[(true,1),(false,1)],by decide⟩,
    ⟨[(false,2),(true,1)],by decide⟩,⟨[(true,2),(false,1)],by decide⟩]

private def verify (ds : List (Distribution Bool)) :=
  let outcomes := enumerate ds
  let expected := ((List.range' 1 ds.length).map some ++ [none]).map fun out =>
    (out,outcomes.count out)
  let deadlines := List.range (ds.length+2)
  let successes := fun n => outcomes.countP fun t => t.any (· ≤ n)
  let cumulative := fun n => (successes n : Rat) / outcomes.length
  let targets : List Rat := [-1/4,0,1/4,1/3,1/2,2/3,3/4,1,5/4] ++ deadlines.map cumulative
  (targets.all fun target =>
    FirstHit.firstAtLeast id ds target == deadlines.find? (fun n => target ≤ cumulative n) &&
    FirstHit.firstAbove id ds target == deadlines.find? (fun n => target < cumulative n)) &&
    (FirstHit.draw id ds).entries == expected &&
    FirstHit.guarantee id ds == deadlines.find? (fun n => successes n == outcomes.length) &&
    FirstHit.expectedAttempts id ds ==
      ((outcomes.map fun t => t.getD ds.length).sum : Rat) / outcomes.length &&
    deadlines.all fun n => FirstHit.probabilityBy id ds n == (successes n : Rat) / outcomes.length

example : (tables.all fun a => tables.all fun b =>
    tables.all fun c => tables.all fun d => verify [a,b,c,d]) = true := by native_decide

private def priced : List (FirstHit.Attempt String) :=
  [⟨2,quarter⟩,⟨0,half⟩,⟨5,certain⟩]

#guard FirstHit.affordable priced 1 == 0
#guard FirstHit.affordable priced 2 == 2
#guard FirstHit.affordable priced 6 == 2
#guard FirstHit.affordable priced 7 == 3
#guard FirstHit.affordable priced 100 == 3
#guard FirstHit.probabilityWithin key priced 2 == 5/8
#guard FirstHit.minimumBudget key priced 0 == some 0
#guard FirstHit.minimumBudget key priced (5/8) == some 2
#guard FirstHit.minimumBudget key priced (3/4) == some 7
#guard FirstHit.minimumBudget key (priced.take 2) 1 == none
#guard FirstHit.minimumBudget key [⟨0,certain⟩] 1 == some 0
#guard FirstHit.minimumBudget key [] 1 == none
#guard FirstHit.expectedSpend key [] 100 == 0
#guard FirstHit.expectedSpend key priced 1 == 0
#guard FirstHit.expectedSpend key priced 6 == 2
#guard FirstHit.expectedSpend key priced 7 == 31/8
#guard (FirstHit.spending key priced 2).entries ==
  [((some 1,2),2),((some 2,2),3),((none,2),3)]
#guard (FirstHit.spending key [⟨1,certain⟩,⟨7,half⟩] 8).entries ==
  [((some 1,1),2),((some 2,8),0),((none,8),0)]

-- Truncate each complete ticket tuple at the first unaffordable attempt.
private def checkCosts (ds : List (Distribution Bool)) (prices : List Nat) :=
  let steps := prices.zipWith FirstHit.Attempt.mk ds
  let outcomes := enumerate ds
  let cost := fun n => (prices.take n).sum
  let budgets := List.range (prices.sum + 2)
  let funded := fun b => ((List.range (ds.length+1)).filter (fun n => cost n ≤ b)).getLast?.getD 0
  let success := fun b =>
    ((outcomes.countP fun t => t.any (· ≤ funded b)) : Rat) / outcomes.length
  (budgets.all fun b =>
    let n := funded b
    let spent := outcomes.map fun t => cost (min (t.getD n) n)
    let actual := FirstHit.spending id steps b
    FirstHit.affordable steps b == n &&
      FirstHit.probabilityWithin id steps b == success b &&
      FirstHit.expectedSpend id steps b == (spent.sum : Rat) / outcomes.length &&
      (List.range (n+1)).all fun k =>
        let result := if k == 0 then none else some k
        let expected := outcomes.countP fun t => (t.filter (· ≤ n)) == result
        actual.probability (fun pair => pair == (result,cost (result.getD n))) ==
          (expected : Rat) / outcomes.length) &&
    [0,1/4,1/2,3/4,1].all fun target =>
      FirstHit.minimumBudget id steps target == budgets.find? (fun b => target ≤ success b)

example : (tables.all fun a => tables.all fun b => tables.all fun c => tables.all fun d =>
    [[2,0,1,3],[0,2,3,0],[0,0,0,0]].all (checkCosts [a,b,c,d])) = true := by native_decide

end GamelibTest.FirstHit
