import Gamelib.Core.FirstHit

namespace GamelibTest.FirstHit
open Gamelib

private def quarter : Distribution String :=
  ⟨[("map",1),("key",1),("map",2),("key",0)],by decide⟩
private def half : Distribution String := ⟨[("key",1),("coin",1)],by decide⟩
private def certain : Distribution String := ⟨[("key",1),("coin",0)],by decide⟩
private def key (s : String) := s == "key"
private def schedule := [quarter,half,certain]

#guard (FirstHit.Streak.mk 2 3).next true == ⟨3,0⟩
#guard (FirstHit.Streak.mk 2 3).next false == ⟨2,4⟩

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

-- Only the last table can hit. Its sole positive row follows a long zero-weight prefix.
private def lateHit (n : Nat) : Bool :=
  let sparse : Distribution Bool := ⟨List.replicate n (false,0) ++ [(true,1)],by simp⟩
  let misses := List.replicate n (Distribution.certain false)
  let ds := misses ++ [sparse]
  let expected := (List.range' 1 n).map fun i => (some i,0)
  (FirstHit.draw id ds).entries == expected ++ [(some (n+1),1),(none,0)] &&
    FirstHit.guarantee id misses == none && FirstHit.guarantee id ds == some (n+1) &&
    FirstHit.probabilityBy id ds n == 0 && FirstHit.probabilityBy id ds (n+1) == 1 &&
    FirstHit.firstAtLeast id ds 1 == some (n+1) && FirstHit.expectedAttempts id ds == n+1

#guard lateHit 100000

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

-- Compare a finite schedule with a streak that forces a hit on the next draw.
private def compareStreak (ds : List (Distribution Bool)) : Bool := Id.run do
  let step := FirstHit.Streak.step id ds
  let goal := fun s : FirstHit.Streak => decide (0 < s.hits)
  for carry in [0:ds.length+2] do
    let remaining := ds.drop carry
    for n in [0:remaining.length+3] do
      let scheduled := (remaining ++ [Distribution.certain true]).take n
      let outcomes := enumerate scheduled
      let rate := (outcomes.countP Option.isSome : Rat) / outcomes.length
      let mean := ((outcomes.map fun out => out.getD scheduled.length).sum : Rat) / outcomes.length
      if FirstHit.reached step goal ⟨0,carry⟩ n != rate then return false
      if FirstHit.expectedSteps step goal ⟨0,carry⟩ n != mean then return false
      if FirstHit.Streak.chance id ds carry n 1 != rate then return false
  return true

#guard compareStreak []
#guard compareStreak [.certain false,.certain false]
#guard compareStreak [⟨[(true,0),(false,2),(true,1),(false,1)],by decide⟩]
example : (tables.all fun a => tables.all fun b =>
    tables.all fun c => compareStreak [a,b,c]) = true := by native_decide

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

open FirstHit.Streak
private def cycleTables := [quarter,half]
#guard chance key cycleTables 0 0 0 == 1
#guard chance key cycleTables 0 0 1 == 0
#guard chance key cycleTables 0 2 1 == 5/8
#guard chance key cycleTables 0 2 2 == 1/16
#guard chance key cycleTables 1 1 1 == 1/2
#guard chance key cycleTables 2 2 2 == 1/4
#guard chance key cycleTables 99 1 1 == 1
#guard chance key cycleTables 1 5 2 == 1
#guard chance key [] 0 5 5 == 1
#guard chance key [] 0 5 6 == 0
#guard minimumDraws key cycleTables 0 2 (1/16) == some 2
#guard minimumDraws key cycleTables 0 2 1 == some 6
#guard minimumDraws key cycleTables 1 2 1 == some 5
#guard minimumDraws key [certain] 0 2 1 == some 2
#guard minimumDraws key cycleTables 0 2 0 == some 0
#guard minimumDraws key cycleTables 0 0 1 == some 0
#guard minimumDraws key cycleTables 0 1 (5/4) == none
#guard (advance key cycleTables ⟨5,2⟩ 1).entries == [(⟨6,0⟩,1)]
#guard (outcomes key cycleTables 99 0).entries == [(⟨0,2⟩,1)]

-- Enumerate two equally likely tickets per draw, including an unused
-- ticket on guaranteed draws. Compare the joint law and all count tails.
private def verifyCycle (a b carry n : Nat) : Bool := Id.run do
  let table := fun (k : Nat) =>
    (⟨[(true,k),(false,2-k)],by simp; omega⟩ : Distribution Bool)
  let schedule := [table a,table b]
  let rolls := (List.range (2^n)).map fun bits =>
    (List.range n).foldl (fun (s : Nat × Nat) j =>
      let win := if s.2 == 0 then a else if s.2 == 1 then b else 2
      if (bits.testBit j).toNat < win then (s.1+1,0) else (s.1,s.2+1)) (0,min carry 2)
  let d := outcomes id schedule carry n
  for h in [:n+2] do
    let num := (rolls.filter fun s => h ≤ s.1).length
    if chance id schedule carry n h != (num : Rat) / rolls.length then return false
    for m in [:3] do
      let cnt := rolls.count (h,m)
      if d.probability (fun x => x == ⟨h,m⟩) != (cnt : Rat) / rolls.length then return false
  return true

example : ((List.range 3).all fun a => (List.range 3).all fun b =>
    (List.range 4).all fun c => (List.range 7).all (verifyCycle a b c)) = true := by native_decide

#guard chance key (List.replicate 1000 half) 0 1000 1 == 1 - 1 / 2^1000
-- Symmetry splits all but the 184,756 sequences with exactly ten hits.
#guard (outcomes key (List.replicate 20 half) 0 20).probability
  (fun s => 10 ≤ s.hits) == (1 + 184756 / 2^20) / 2

-- Carry skips the certain hit and exposes the high-weight tables.
private def heavyTail :=
  let table : Distribution String := ⟨[("key",2^254),("coin",3*2^254)],by decide⟩
  certain :: List.replicate 1000 table
#guard FirstHit.probabilityBy key heavyTail 1001 == 1
#guard chance key heavyTail 0 1001 1 == 1
#guard chance key heavyTail 1 2 1 == 7/16

end GamelibTest.FirstHit
