import Gamelib.Core.Threshold.Basic
import Gamelib.Core.Threshold.Changes
import Gamelib.Core.Threshold.Pairs
import Gamelib.Simulation.AttemptMenu
import Gamelib.Simulation.AttemptEfficiency

namespace GamelibTest.AttemptMenu
open Gamelib

private def priced (options : List Nat) (price : Nat → Nat) : Gamelib.AttemptMenu Nat Nat where
  goal _ := false
  actions _ := options
  draw _ a := ⟨price a,.certain a⟩

-- Only the final option is free. At full budget the first positive tie wins.
#guard
  let menu := priced (List.range 100000) fun a => if a == 99999 then 0 else 1
  menu.bestStep 0 1 (fun _ _ => 1) == ⟨some 0,1⟩ &&
    menu.bestStep 0 1 (fun _ _ => 0) == ⟨none,0⟩ &&
    menu.bestStep 0 0 (fun _ _ => 1) == ⟨some 99999,1⟩

-- Compute the maximum affordable score first, then find its earliest occurrence.
private def compareStep (options : List Nat) (budget : Nat) : Bool :=
  let price := fun a : Nat => a % 3
  let score := fun a : Nat => ((a / 2 : Nat) : Rat) / 2
  let affordable := options.filter fun a => price a ≤ budget
  let value := (affordable.map score).foldl max 0
  let choice := affordable.find? fun a => 0 < value && score a == value
  (priced options price).bestStep 0 budget (fun a _ => score a) == ⟨choice,value⟩

#guard
  let extend := fun rows => rows.flatMap fun row => (List.range 6).map (· :: row)
  let pairs := extend (extend [[]])
  let menus := [[]] ++ extend [[]] ++ pairs ++ extend pairs
  menus.all fun options => (List.range 3).all (compareStep options)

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

-- Enumerate the small decision trees without caching, then count distinct keys.
private def visited (menu : Gamelib.AttemptMenu Nat Nat) (s b : Nat) :
    Nat → List (Nat × Nat × Nat)
  | 0 => [(s,b,0)]
  | n+1 =>
    (s,b,n+1) :: (if menu.goal s then [] else
      (menu.actions s).flatMap fun a =>
        let step := menu.draw s a
        if b < step.cost then [] else
          step.table.entries.flatMap fun (next,weight) =>
            if 0 < weight then visited menu next (b-step.cost) n else [])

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
  let requests := [0,1,2,3,1].map fun b => (0,b,2)
  let best := menu.solveMany requests
  let efficient := menu.solveEfficientMany requests
  best.1 == requests.map (fun (s,b,n) => menu.best s b n) &&
    efficient.1 == requests.map (fun (s,b,n) => menu.efficient s b n) &&
    best.2 == (requests.flatMap fun (s,b,n) => visited menu s b n).eraseDups.length &&
    best.2 == efficient.2 &&
    best.2 == (menu.solveMany requests.reverse).2 &&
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

-- The second and third requests already occur below the first one.
private def batch := [(false,3,3),(false,2,2),(true,1,1),(false,3,3)]
#guard repeatDraw.solveMany batch ==
  ([⟨some false,7/8⟩,⟨some false,3/4⟩,⟨none,1⟩,⟨some false,7/8⟩],7)
#guard repeatDraw.solveEfficientMany batch ==
  ([⟨some false,⟨7/8,7/4⟩⟩,⟨some false,⟨3/4,3/2⟩⟩,⟨none,⟨1,0⟩⟩,⟨some false,⟨7/8,7/4⟩⟩],7)
#guard repeatDraw.solveMany [] == ([],0)
#guard repeatDraw.solveEfficientMany [] == ([],0)
#guard (repeatDraw.solveMany (batch ++ [(false,1,2),(false,2,1)])).2 == 13
#guard (repeatDraw.successRule.prepareMany batch).1 false 1 5 == ⟨some false,1/2⟩
#guard (repeatDraw.efficiencyRule.prepareMany []).1 false 1 5 == ⟨some false,⟨1/2,1⟩⟩

-- No finite horizon can exceed probability one, even with free retries.
#guard free.reaches false 0 (10^12) 0
#guard !free.reachesCached false 0 (10^12) (3/2)
#guard free.minimumBudget false (10^12) (10^12) (3/2) == none
#guard free.minimumBudgetCached false (10^12) (10^12) (-1/3) == some 0
#guard free.minimumAttempts false 0 (10^12) (3/2) == none
#guard free.resourceFrontier false (10^12) (10^12) (3/2) == []
#guard repeatDraw.reaches false 3 3 (7/8)
#guard !repeatDraw.reachesCached false 3 3 (8/9)
#guard repeatDraw.reachesCached true 0 0 1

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

private def countdown : Gamelib.AttemptMenu Nat Unit where
  goal s := s == 0
  actions _ := [()]
  draw s _ := ⟨1,.certain (s-1)⟩

-- The terminal request and the midpoint already occur in the first countdown.
private def checkCountdown (n : Nat) : Bool :=
  let start := (n,n,n)
  let mid := n/2
  let requests := [start,(0,0,0),(mid,mid,mid),start]
  let win : PolicyValue Unit := ⟨some (),1⟩
  let result := countdown.solve n n n
  let efficient := countdown.solveEfficient n n n
  result.first == win && result.count == n+1 &&
    efficient.first == ⟨some (),⟨1,n⟩⟩ && efficient.count == n+1 &&
    countdown.solveMany requests == ([win,⟨none,1⟩,win,win],n+1) &&
    countdown.solveEfficientMany requests ==
      ([efficient.first,⟨none,⟨1,0⟩⟩,⟨some (),⟨1,mid⟩⟩,efficient.first],n+1)

#guard checkCountdown 20000

-- The only changing cache key in this free loop is the remaining attempt count.
private def retryLoop : Gamelib.AttemptMenu Nat Unit :=
  {countdown with draw := fun s _ => ⟨0,.certain s⟩}

#guard
  let n := 20000
  let result := retryLoop.solve 1 0 n
  let efficient := retryLoop.solveEfficient 1 0 n
  let requests := [(1,0,n),(1,0,0),(1,0,n)]
  result.first == ⟨none,0⟩ && result.count == n+1 &&
    efficient.first == ⟨none,⟨0,0⟩⟩ && efficient.count == n+1 &&
    retryLoop.solveMany requests == (List.replicate 3 result.first,n+1) &&
    retryLoop.solveEfficientMany requests == (List.replicate 3 efficient.first,n+1)

-- Prepare only the unaffordable root. A larger budget unlocks a paid countdown,
-- while a different starting state loops for free. Neither query changes the root.
private def checkOutside (n : Nat) : Bool :=
  let menu := {countdown with draw := fun s a =>
    if s > n then retryLoop.draw s a else countdown.draw s a}
  let solved := menu.solve n 0 n
  let efficient := menu.solveEfficient n 0 n
  let checkPolicy := fun (policy : AttemptPolicy Nat) =>
    (policy.choose n n n).any (fun step => step.cost == 1 && step.table.entries == [(n-1,1)]) &&
      (policy.choose (n+1) 0 n).isNone && (policy.choose n 0 n).isNone
  let checkScore := fun (lookup : Nat → Nat → Nat → PolicyValue Unit) =>
    lookup n n n == ⟨some (),1⟩ && lookup (n+1) 0 n == ⟨none,0⟩ && lookup n 0 n == ⟨none,0⟩
  let checkSpend := fun (lookup : Nat → Nat → Nat → AttemptMenu.Decision Unit) =>
    lookup n n n == ⟨some (),⟨1,n⟩⟩ && lookup (n+1) 0 n == ⟨none,⟨0,0⟩⟩ &&
      lookup n 0 n == ⟨none,⟨0,0⟩⟩
  let one := menu.successRule.prepareOnDemand n 0 n
  let oneSpend := menu.efficiencyRule.prepareOnDemand n 0 n
  -- One more request adds the last paid step and its terminal successor.
  let requests := [(n,0,n),(1,1,1),(n,0,n)]
  let many := menu.successRule.prepareManyOnDemand requests
  let manySpend := menu.efficiencyRule.prepareManyOnDemand requests
  checkPolicy solved.policy && checkPolicy efficient.policy &&
    solved.count == 1 && efficient.count == 1 &&
    checkScore one.1 && checkSpend oneSpend.1 && one.2 == 1 && oneSpend.2 == 1 &&
    checkScore many.1 && checkSpend manySpend.1 && many.2 == 3 && manySpend.2 == 3 &&
    many.1 1 1 1 == ⟨some (),1⟩ && manySpend.1 1 1 1 == ⟨some (),⟨1,1⟩⟩

#guard checkOutside 20000

-- States 6 through 3 cost one coin each on the way to state 1. There, buying
-- wins for three coins. Drawing wins for one coin or needs one more at state 2.
private def fork : Gamelib.AttemptMenu Nat Bool where
  goal s := s == 0
  actions s := if s == 1 then [false,true] else [false]
  draw s takeDraw :=
    if s == 1 then
      if takeDraw then ⟨1,⟨[(0,1),(2,1),(99,0),(2,1)],by decide⟩⟩
      else ⟨3,.certain 0⟩
    else ⟨1,.certain (if s == 3 then 1 else if s == 2 then 0 else s-1)⟩

-- Only the seven decisions below the midpoint are prepared. A miss can reach
-- that midpoint or pass through it with fewer coins and a different winning chance.
#guard
  let score := fork.successRule.prepareOnDemand 4 5 4
  let spend := fork.efficiencyRule.prepareOnDemand 4 5 4
  score.1 6 7 6 == ⟨some false,1⟩ && spend.1 6 7 6 == ⟨some false,⟨1,17/3⟩⟩ &&
    score.1 6 5 6 == ⟨some false,1/3⟩ && spend.1 6 5 6 == ⟨some false,⟨1/3,5⟩⟩ &&
    score.1 1 1 2 == ⟨some true,1/3⟩ && spend.1 1 1 2 == ⟨some true,⟨1/3,1⟩⟩ &&
    score.1 1 3 2 == ⟨some false,1⟩ && spend.1 1 3 2 == ⟨some true,⟨1,5/3⟩⟩ &&
    score.1 4 5 4 == ⟨some false,1⟩ && spend.1 4 5 4 == ⟨some false,⟨1,11/3⟩⟩ &&
    score.2 == 7 && spend.2 == 7

-- Both budgets share the terminal key (0,0,1). The repeated child at state 2
-- contributes twice to the odds and once to the table for each balance.
#guard
  let requests := [(4,5,4),(4,3,4),(4,5,4)]
  let score := fork.successRule.prepareManyOnDemand requests
  let spend := fork.efficiencyRule.prepareManyOnDemand requests
  score.1 6 6 6 == ⟨some false,1⟩ && spend.1 6 6 6 == ⟨some false,⟨1,17/3⟩⟩ &&
    score.1 4 3 4 == ⟨some false,1/3⟩ && spend.1 4 3 4 == ⟨some false,⟨1/3,3⟩⟩ &&
    score.1 4 5 4 == ⟨some false,1⟩ && spend.1 4 5 4 == ⟨some false,⟨1,11/3⟩⟩ &&
    score.2 == 11 && spend.2 == 11

-- Action 2 enters the prepared countdown immediately. Actions 1 and 0 take
-- a detour that can finish early. Both branches can rejoin at depth n-2.
private def rejoin (n : Nat) : Gamelib.AttemptMenu Nat Nat where
  goal s := s == 0
  actions s := if s == n+1 then [2,1,0] else [0]
  draw s a :=
    if s == n+1 then ⟨1,.certain (if a == 2 then n else n+2)⟩
    else if s == n+2 then ⟨1,⟨[(n+3,1),(n+4,1)],by simp⟩⟩
    else if s == n+3 then ⟨1,.certain (n-2)⟩
    else if s == n+4 then ⟨1,⟨[(0,1),(n-2,1)],by simp⟩⟩
    else ⟨1,.certain (s-1)⟩

-- Every choice wins. The detour costs three coins plus the remaining
-- countdown on three of four runs. The first of the two cheaper choices wins.
#guard
  let n := 20000
  let menu := rejoin n
  let score := menu.successRule.prepareOnDemand n n n
  let spend := menu.efficiencyRule.prepareOnDemand n n n
  let remaining : Rat := n-2
  score.1 (n+1) (n+1) (n+1) == ⟨some 2,1⟩ &&
    spend.1 (n+1) (n+1) (n+1) == ⟨some 1,⟨1,3 + 3/4 * remaining⟩⟩ &&
    score.1 (n-2) (n-2) (n-2) == ⟨some 0,1⟩ &&
    spend.1 (n-2) (n-2) (n-2) == ⟨some 0,⟨1,remaining⟩⟩ &&
    score.1 n n n == ⟨some 0,1⟩ && spend.1 n n n == ⟨some 0,⟨1,n⟩⟩ &&
    score.2 == n+1 && spend.2 == n+1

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

-- A custom rule can answer a miss directly without expanding its successor tree.
#guard prepared.1 false (10^30) (10^30) == 10^30
#guard (remaining.prepareMany [(false,3,5)]).1 false (10^30) (10^30) == 10^30

end GamelibTest.AttemptMenu
