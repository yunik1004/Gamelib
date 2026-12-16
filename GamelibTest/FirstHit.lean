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

private def gem (item : Nat) := item != 0
private def gems : Guaranteed gem :=
  ⟨⟨[(1,1),(2,2),(1,1),(0,0)],by decide⟩,by decide⟩
private def pool : List (Distribution Nat) := [⟨[(0,1),(1,1)],by decide⟩]
private def keep (bag : List Nat) (a : Nat) := a :: bag

#guard (Guaranteed.check gem gems.table).isSome
#guard (Guaranteed.check gem (Distribution.certain 0)).isNone
#guard (Guaranteed.check gem ⟨[(1,3),(0,1)],by decide⟩).isNone
#guard (rewards gem pool gems keep [7] 0 0).entries == [((⟨0,0⟩,[7]),1)]
#guard (rewards gem pool gems keep [] 0 2).probability (fun x => x.2 == [2,0]) == 1/4
#guard (rewards gem pool gems keep [] 0 2).probability (fun x => x.2 == [0,1]) == 1/4
#guard (rewards gem pool gems keep [] 1 2).probability (fun x => x.2 == [2,0]) == 0
#guard (rewards gem [] gems keep [] 99 2).probability (fun x => x.2 == [2,2]) == 1/4
#guard (advanceRewards gem pool gems keep (⟨4,1⟩,[7]) 1).probability
  (fun x => x == (⟨5,0⟩,[2,7])) == 1/2

example (carry n : Nat) :
    ∀ x ∈ (rewards gem pool gems keep [] carry n).entries.map Prod.fst,
      x.2.length = n ∧ x.2.countP gem = x.1.hits := by
  apply rewards_preserves gem pool gems keep [] carry n
    (fun i s xs => xs.length = i ∧ xs.countP gem = s.hits)
  · simp
  · intro i s xs ih a
    cases h : gem a <;> simp [keep,ih,h]

-- Compare all two-ticket ordinary tables on three item IDs with direct
-- enumeration. A forced draw uses either of the two nonzero IDs.
private def verifyItems (a b carry n : Nat) : Bool := Id.run do
  let tables : List (Distribution Nat) := [⟨[(a,1),(b,1)],by simp⟩]
  let actual := rewards gem tables gems keep [] carry n
  let runs := (List.range (2^n)).map fun bits =>
    (List.range n).foldl (fun (x : FirstHit.Streak × List Nat) j =>
      let item := if x.1.misses == 1 then 1 + (bits.testBit j).toNat
        else if bits.testBit j then a else b
      let next := if item == 0 then FirstHit.Streak.mk x.1.hits 1 else ⟨x.1.hits+1,0⟩
      (next,item::x.2)) (⟨0,min carry 1⟩,[])
  for x in runs.eraseDups do
    if actual.probability (· == x) != (runs.count x : Rat) / runs.length then return false
  return true

example : ((List.range 3).all fun a => (List.range 3).all fun b =>
    (List.range 3).all fun c => (List.range 6).all (verifyItems a b c)) = true := by native_decide

-- A player receives gem 1 once, then gem 2. After gem 1 the first
-- ordinary draw of each cycle always misses.
private def collection (limit : Nat) : RewardPolicy gem (List Nat) where
  limit := limit
  ordinary bag i :=
    if 1 ∈ bag then
      if i.val == 0 then .certain 0 else ⟨[(0,1),(2,1)],by decide⟩
    else ⟨[(0,1),(1,1)],by decide⟩
  forced bag :=
    if 1 ∈ bag then ⟨⟨[(0,0),(2,1)],by decide⟩,by decide⟩
    else ⟨.certain 1,by decide⟩
  record := keep

#guard ((collection 0).outcomes [] 99 2).entries == [((⟨2,0⟩,[2,1]),1)]
#guard ((collection 1).outcomes [] 0 2).probability (fun x => x.1.hits == 2) == 0
#guard ((collection 2).outcomes [1] 1 1).probability (fun x => x.2 == [2,1]) == 1/2
#guard ((collection 2).outcomes [1] 3 0).entries == [((⟨0,2⟩,[1]),1)]

example (limit carry n : Nat) :
    ∀ x ∈ ((collection limit).outcomes [] carry n).entries.map Prod.fst,
      x.2.count 1 ≤ 1 := by
  apply (collection limit).preserves [] carry n (fun _ _ bag => bag.count 1 ≤ 1)
  · decide
  · intro i s bag ih a w row pos
    simp only [RewardPolicy.table,collection] at row
    simp only [collection,keep,List.count_cons]
    by_cases owned : 1 ∈ bag
    · simp [owned,apply_ite] at row
      split at row <;> simp_all [Distribution.certain] <;> grind
    · simp [List.count_eq_zero_of_not_mem owned]
      split <;> decide

private def verifyCollection (limit carry n : Nat) (bag : List Nat) : Bool := Id.run do
  let actual := (collection limit).outcomes bag carry n
  let runs := (List.range (2^n)).map fun bits =>
    (List.range n).foldl (fun (x : FirstHit.Streak × List Nat) j =>
      let owned := x.2.contains 1
      let success := x.1.misses == limit ||
        (bits.testBit j && (!owned || x.1.misses > 0))
      if success then (⟨x.1.hits+1,0⟩,(if owned then 2 else 1)::x.2)
      else (⟨x.1.hits,x.1.misses+1⟩,0::x.2)) (⟨0,min carry limit⟩,bag)
  for x in runs.eraseDups do
    if actual.probability (· == x) != (runs.count x : Rat) / runs.length then return false
  return true

example : ((List.range 3).all fun limit => (List.range 4).all fun carry =>
    (List.range 6).all fun n => [[],[1]].all (verifyCollection limit carry n)) = true := by
  native_decide

private def toggle (b : Bool) := Distribution.certain (!b)
#guard (FirstHit.runUntil toggle id true 5).entries == [((0,true),1)]
#guard (FirstHit.runUntil toggle id false 0).entries == [((0,false),1)]
#guard (FirstHit.runUntil toggle id false 2).entries == [((1,true),1)]
#guard FirstHit.minimumDeadline toggle id false 1 0 == none
#guard FirstHit.minimumDeadline toggle id false 1 1 == some 1
#guard FirstHit.minimumDeadline toggle id true 1 0 == some 0
#guard FirstHit.minimumDeadline toggle id false 0 0 == some 0
#guard FirstHit.minimumDeadline toggle id true (5/4) 5 == none

private def retryGem (_ : Bool) : Distribution Bool := ⟨[(true,1),(false,3)],by decide⟩
#guard (FirstHit.runUntil retryGem id false 2).probability (· == (2,true)) == 3/16
#guard (FirstHit.runUntil retryGem id false 2).probability (· == (2,false)) == 9/16
#guard (FirstHit.runUntil retryGem id false 2).expectation (fun x => x.1) == 7/4
#guard FirstHit.minimumDeadline retryGem id false (7/16) 12 == some 2
#guard FirstHit.minimumDeadline retryGem id false (1/2) 12 == some 3

-- Generate full paths even after success. Locate the first matching state
-- independently of the absorbing transition used by runUntil.
private def checkStop (code mask : Nat) (start : Bool) (n : Nat) : Bool := Id.run do
  let goal := fun (x : Bool) => mask.testBit x.toNat
  let next := fun (x coin : Bool) => code.testBit (2*x.toNat + coin.toNat)
  let step := fun x => (⟨[(next x false,1),(next x true,1)],by simp⟩ : Distribution Bool)
  let paths := (List.range (2^n)).map fun bits =>
    let states := (List.range n).scanl (fun x i => next x (bits.testBit i)) start
    let i := min n (states.findIdx goal)
    (i,states[i]!)
  let byTime := fun k : Nat =>
    ((paths.countP (fun x => x.1 ≤ k && goal x.2)) : Rat) / paths.length
  if FirstHit.reached step goal start n != byTime n then return false
  for rate in [(-1/4 : Rat),0,1/4,1/2,3/4,1,5/4] do
    let expected := (List.range (n+1)).find? fun k => rate ≤ byTime k
    if FirstHit.minimumDeadline step goal start rate n != expected then return false
  let result := FirstHit.runUntil step goal start n
  for x in paths.eraseDups do
    if result.probability (· == x) != (paths.count x : Rat) / paths.length then return false
  return true

example : ((List.range 16).all fun code => (List.range 4).all fun mask =>
    [false,true].all fun start => (List.range 5).all (checkStop code mask start)) = true := by
  native_decide

-- Every win has a distinct state and time. A miss increments the counter.
private def chase (s : Nat × Bool) : Distribution (Nat × Bool) :=
  ⟨[((s.1,true),1),((s.1+1,false),99),((0,true),0)],by simp⟩

example : FirstHit.reached chase Prod.snd (0,false) 1000 = 1 - (99/100 : Rat)^1000 := by
  native_decide

example : FirstHit.minimumDeadline chase Prod.snd (0,false)
    (1 - (99/100 : Rat)^1000) 1000 = some 1000 := by native_decide

example : FirstHit.minimumDeadline chase Prod.snd (0,false)
    (1 - (99/100 : Rat)^1000) 999 = none := by native_decide

end GamelibTest.FirstHit
