import Gamelib.Simulation.AttemptEfficiency

namespace GamelibTest.AttemptMenu
open Gamelib

private def expedition : Gamelib.AttemptMenu Nat String where
  goal := (· == 2)
  actions _ := ["search","buy"]
  draw s a :=
    if a == "search" then ⟨1,⟨[(1,1),(2,1)],by decide⟩⟩
    else ⟨if s == 1 then 1 else 4,.certain 2⟩

#guard expedition.best 0 1 1 == ⟨some "search",1/2⟩
#guard expedition.best 0 2 2 == ⟨some "search",1⟩
#guard expedition.best 1 1 1 == ⟨some "buy",1⟩
#guard expedition.best 0 4 1 == ⟨some "buy",1⟩
#guard expedition.best 0 4 2 == ⟨some "search",1⟩
#guard expedition.best 0 0 2 == ⟨none,0⟩
#guard expedition.best 0 4 0 == ⟨none,0⟩
#guard expedition.best 2 0 0 == ⟨none,1⟩
#guard expedition.minimumBudget 0 1 3 1 == none
#guard expedition.minimumBudget 0 2 4 1 == some 2
#guard expedition.minimumBudget 0 2 0 0 == some 0
#guard expedition.minimumBudget 2 0 0 1 == some 0
#guard expedition.policy.successChance 0 2 2 == 1
#guard (expedition.policy.outcomes 0 2 2).expectation (fun r => r.spent) == 3/2
#guard ({expedition with actions := fun _ => []}).best 0 4 2 == ⟨none,0⟩
#guard ({expedition with draw := fun _ _ => ⟨0,.certain 0⟩}).best 0 4 2 == ⟨none,0⟩
#guard ({expedition with draw := fun _ _ => ⟨0,.certain 2⟩}).best 0 0 1 == ⟨some "search",1⟩

#guard expedition.actionValues 0 4 1 ==
  [.available "search" 1 (1/2) (1/2),.available "buy" 4 1 0]
#guard expedition.actionValues 0 4 2 ==
  [.available "search" 1 1 0,.available "buy" 4 1 0]
#guard expedition.actionValues 0 2 2 ==
  [.available "search" 1 1 0,.unavailable "buy" 4]
#guard (expedition.actionValues 2 4 1).isEmpty
#guard (expedition.actionValues 0 4 0).isEmpty
#guard (expedition.startWith? 2 4 1 "buy").isNone
#guard (expedition.startWith? 0 4 0 "buy").isNone
#guard (expedition.startWith? 0 4 2 "unknown").isNone
#guard (expedition.startWith? 0 2 2 "buy").isNone
#guard (expedition.startWith? 0 4 2 "buy").map (fun p =>
  (p.outcomes 0 4 2).expectation (fun r => r.spent)) == some 4
#guard (expedition.startWith? 0 4 2 "search").map (fun p =>
  (p.outcomes 0 4 2).expectation (fun r => r.spent)) == some (3/2)

#guard expedition.budgetCurve 0 1 3 == [(0,0),(1,1/2)]
#guard expedition.budgetCurve 0 1 4 == [(0,0),(1,1/2),(4,1)]
#guard expedition.budgetCurve 0 2 4 == [(0,0),(1,1/2),(2,1)]
#guard expedition.budgetCurve 0 2 0 == [(0,0)]
#guard expedition.budgetCurve 0 0 4 == [(0,0)]
#guard expedition.budgetCurve 2 0 4 == [(0,1)]
#guard ({expedition with actions := fun _ => []}).budgetCurve 0 2 4 == [(0,0)]

-- Free success and a distant last jump exercise both endpoints.
private def distant : Gamelib.AttemptMenu Bool Bool where
  goal := id
  actions _ := [false,true]
  draw _ paid := if paid then ⟨10^12,.certain true⟩
    else ⟨0,⟨[(true,1),(false,3)],by decide⟩⟩

#guard distant.budgetCurve false 1 (10^12-1) == [(0,1/4)]
#guard distant.budgetCurve false 1 (10^12) == [(0,1/4),(10^12,1)]
#guard Threshold.changePoints id 32 == (List.range 33).map (fun i => (i,i))
#guard Threshold.changePoints (fun n => 10-n/3) 14 == [(0,10),(3,9),(6,8),(9,7),(12,6)]

#guard expedition.resourceFrontier 0 4 4 1 == [(1,4),(2,2)]
#guard expedition.resourceFrontier 0 1 4 1 == [(1,4)]
#guard expedition.resourceFrontier 0 4 3 1 == [(2,2)]
#guard expedition.resourceFrontier 0 4 1 1 == []
#guard expedition.resourceFrontier 0 4 4 (1/2) == [(1,1)]
#guard expedition.resourceFrontier 0 0 0 0 == [(0,0)]
#guard expedition.resourceFrontier 2 4 4 1 == [(0,0)]
#guard expedition.resourceFrontier 0 4 4 (3/2) == []
#guard distant.resourceFrontier false 4 (10^12) (7/16) == [(1,10^12),(2,0)]

#guard expedition.minimumAttempts 0 4 4 1 == some 1
#guard expedition.minimumAttempts 0 2 4 1 == some 2
#guard expedition.minimumAttempts 0 2 1 1 == none
#guard expedition.minimumAttempts 0 0 0 0 == some 0
#guard expedition.minimumAttempts 2 0 0 1 == some 0
#guard expedition.minimumAttempts 0 1 8 1 == none

private def free : Gamelib.AttemptMenu Bool Unit where
  goal := id
  actions _ := [()]
  draw _ _ := ⟨0,⟨[(true,1),(false,1)],by decide⟩⟩

#guard free.minimumAttempts false 0 (10^12) (15/16) == some 4
#guard free.minimumAttempts false 0 5 (31/32) == some 5
#guard free.minimumAttempts false 0 4 (31/32) == none
#guard free.resourceFrontier false (10^12) 10 (15/16) == [(4,0)]
#guard free.resourceFrontier false (10^12) 10 0 == [(0,0)]
#guard free.resourceFrontier false 8 10 1 == []
#guard distant.resourceFrontier false (10^12) (10^12) (7/16) == [(1,10^12),(2,0)]

-- Pay once to enter. Every miss then gives a free retry.
private def entry : Gamelib.AttemptMenu Nat Bool where
  goal := (· == 2)
  actions s := if s == 0 then [true,false] else [false]
  draw s fast := if fast then ⟨9,.certain 2⟩
    else ⟨if s == 0 then 3 else 0,⟨[(2,1),(1,1)],by decide⟩⟩

#guard entry.resourceFrontier 0 (10^12) 10 (15/16) == [(1,9),(4,3)]
#guard entry.resourceFrontier 0 (10^12) 3 (15/16) == [(4,3)]
#guard entry.resourceFrontier 0 (10^12) 2 (15/16) == []
#guard entry.resourceFrontier 0 3 10 (15/16) == [(1,9)]
#guard entry.resourceFrontier 0 3 0 0 == [(0,0)]
#guard entry.resourceFrontier 2 3 0 1 == [(0,0)]
#guard ({entry with actions := fun _ => []}).resourceFrontier 0 10 10 1 == []

example : (List.range 65).all (fun cap => (List.range 67).all fun k =>
    Threshold.findGrowing? (fun n => k ≤ n) cap == (if k ≤ cap then some k else none)) = true :=
  by native_decide

-- Compare every upward closure of a subset of a 3-by-3 grid with exhaustive search.
private def checkPairs (mask : Nat) :=
  let grid := (List.range 3).flatMap fun x => (List.range 3).map fun y => (x,y)
  let points := grid.filter fun (x,y) => mask.testBit (3*x+y)
  let passes := fun x y => points.any fun (i,j) => i ≤ x && j ≤ y
  (List.range 4).all fun lower =>
    let feasible := grid.filter fun (x,y) => lower ≤ y && passes x y
    let expected := feasible.filter fun (x,y) =>
      !(feasible.any fun (i,j) => i ≤ x && j ≤ y && (i,j) != (x,y))
    Threshold.minimalPairsFrom passes lower 2 2 == expected &&
      (lower != 0 || Threshold.minimalPairs passes 2 2 == expected)

example : (List.range 512).all checkPairs = true := by native_decide

-- Buying appears first and guarantees success. Searching can match it in two draws.
private def reversed := {expedition with actions := fun _ => ["buy","search"]}
#guard reversed.efficient 0 4 1 == ⟨some "buy",⟨1,4⟩⟩
#guard reversed.best 0 4 2 == ⟨some "buy",1⟩
#guard reversed.efficient 0 4 2 == ⟨some "search",⟨1,3/2⟩⟩
#guard reversed.efficientPolicy.expectedSpend 0 4 2 == 3/2
#guard reversed.efficient 0 1 1 == ⟨some "search",⟨1/2,1⟩⟩
#guard reversed.efficient 0 0 2 == ⟨none,⟨0,0⟩⟩
#guard reversed.efficient 0 4 0 == ⟨none,⟨0,0⟩⟩
#guard reversed.efficient 2 0 0 == ⟨none,⟨1,0⟩⟩
#guard ({reversed with draw := fun _ _ => ⟨0,.certain 0⟩}).efficient 0 4 2 == ⟨none,⟨0,0⟩⟩
#guard ({reversed with draw := fun _ _ => ⟨0,.certain 2⟩}).efficient 0 4 2 ==
  ⟨some "buy",⟨1,0⟩⟩

-- The free opening leads to a mandatory cost of four for a guaranteed win.
private def detour : Gamelib.AttemptMenu Nat Bool where
  goal := (· == 2)
  actions s := if s == 0 then [false,true] else [false]
  draw s a := if s == 1 then ⟨4,.certain 2⟩ else if a then ⟨2,.certain 2⟩ else ⟨0,.certain 1⟩

#guard detour.efficient 0 4 2 == ⟨some true,⟨1,2⟩⟩

-- A miss leads to state 0 or 1. Compare the selected policy with all 27 combinations
-- of first draw and second draw after each possible miss, including stopping.
private def verify (code : Nat) :=
  let menu : Gamelib.AttemptMenu Nat Nat := {
    goal := (· == 2)
    actions := fun _ => [0,1]
    draw := fun s a =>
      let wins := code / 3^(2*s+a) % 3
      ⟨s+a,⟨[(2,wins),(a,2-wins)],by simp; omega⟩⟩ }
  let alternative := fun (n : Nat) => ({
    goal := menu.goal
    choose := fun s _ left =>
      let a := n / 3^(if left == 2 then 0 else s+1) % 3
      if a == 2 then none else some (menu.draw s a) } : AttemptPolicy Nat)
  let values := (List.range 4).map fun b => (List.range 27).foldl
    (fun v i => max v ((alternative i).successChance 0 b 2)) (0 : Rat)
  let expectedCurve := values.zipIdx.filterMap fun (v,b) =>
    if b == 0 || values[b-1]? != some v then some (b,v) else none
  menu.budgetCurve 0 2 3 == expectedCurve &&
    (values.zipIdx.all fun (v,b) =>
      let solved := menu.solve 0 b 2
      let choices := [0,1].map fun a =>
        let chance := (List.range 9).foldl (fun best i =>
          max best ((alternative (3*i+a)).successChance 0 b 2)) (0 : Rat)
        if a ≤ b then AttemptMenu.ActionValue.available a a chance (v-chance)
        else .unavailable a a
      let d := menu.efficient 0 b 2
      let cached := menu.solveEfficient 0 b 2
      cached.first == d && cached.count == solved.count &&
        cached.policy.successChance 0 b 2 == v && cached.policy.expectedSpend 0 b 2 == d.score.spend &&
        d.score.chance == v && menu.efficientPolicy.successChance 0 b 2 == v &&
        menu.efficientPolicy.expectedSpend 0 b 2 == d.score.spend &&
        ((List.range 27).all fun i => (alternative i).successChance 0 b 2 != v ||
          d.score.spend ≤ (alternative i).expectedSpend 0 b 2) &&
        menu.actionValues 0 b 2 == choices &&
        (choices.all fun row => match row with
          | .available a _ chance _ =>
            (menu.startWith? 0 b 2 a).map (fun p => p.successChance 0 b 2) == some chance
          | .unavailable a _ => (menu.startWith? 0 b 2 a).isNone) &&
        solved.first == menu.best 0 b 2 && solved.first.value == v &&
        solved.policy.successChance 0 b 2 == v && menu.policy.successChance 0 b 2 == v) &&
    [0,1/4,1/2,3/4,1].all fun t =>
      let expected := values.findIdx? (fun v => t ≤ v)
      menu.minimumBudget 0 2 3 t == expected && menu.minimumBudgetCached 0 2 3 t == expected

example : (List.range 81).all verify = true := by native_decide

private def repeatDraw : Gamelib.AttemptMenu Bool Bool where
  goal := id
  actions _ := [false,true]
  draw _ a := if a then ⟨1,⟨[(true,1),(false,3)],by decide⟩⟩
    else ⟨1,⟨[(true,1),(false,1)],by decide⟩⟩

private def long := repeatDraw.solve false 256 256
#guard long.count == 513
#guard long.first == ⟨some false,((2^256-1 : Nat) : Rat) / 2^256⟩
#guard repeatDraw.minimumBudgetCached false 64 64 (15/16) == some 4
#guard (repeatDraw.solve false 0 256).count == 1
#guard (repeatDraw.solve true 256 256).count == 1
#guard (repeatDraw.solve false 1 0).count == 1
#guard (repeatDraw.solve false 0 0).policy.successChance false 2 2 == 3/4

private def efficientLong := repeatDraw.solveEfficient false 256 256
#guard efficientLong.count == 513
#guard efficientLong.first == ⟨some false,⟨long.first.value,2 * long.first.value⟩⟩
#guard (repeatDraw.solveEfficient false 0 256).count == 1
#guard (repeatDraw.solveEfficient true 256 256).first == ⟨none,⟨1,0⟩⟩
#guard (repeatDraw.solveEfficient false 0 0).policy.expectedSpend false 2 2 == 3/2
#guard (reversed.solveEfficient 0 4 2).policy.expectedSpend 0 4 2 == 3/2

-- A zero-weight successor must not make a new branch in the prepared table.
private def sparse : Gamelib.AttemptMenu Nat Bool where
  goal := (· == 2)
  actions _ := [false,true]
  draw s _ := ⟨0,⟨[(s,1),(s+1,0)],by simp⟩⟩

#guard (sparse.solveEfficient 0 0 32).count == 33
#guard (sparse.solveEfficient 0 0 32).first == ⟨none,⟨0,0⟩⟩
#guard (sparse.solve 0 0 32).count == 33
#guard (sparse.solve 0 0 32).first == ⟨none,0⟩

#guard ({sparse with actions := fun _ => [false]}).efficient 0 0 32 == ⟨none,⟨0,0⟩⟩
#guard sparse.actionValues 0 0 32 == [.available false 0 0 0,.available true 0 0 0]
#guard (repeatDraw.actionValues false 64 64).length == 2

-- Count how many paid draws remain if every draw misses.
private def remaining : AttemptMenu.Recurrence repeatDraw Nat where
  direct hit b n := if hit then 0 else min b n
  step _ b _ next := if b == 0 then 0 else 1 + next false (b-1)
  step_eq s b n miss := by
    cases s
    · simp
      split <;> omega
    · contradiction

private def prepared := remaining.prepare false 3 5
#guard prepared.2 == 7
#guard prepared.1 false 3 5 == 3
#guard prepared.1 false 1 3 == 1
#guard prepared.1 true 2 4 == 0
#guard prepared.1 false 10 7 == 7

end GamelibTest.AttemptMenu
