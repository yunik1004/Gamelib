import Gamelib.Time.Transition
import Gamelib.Verification.Assignment.Optimization.Minimum
import Gamelib.Verification.Residency

namespace GamelibTest.Residency
open Gamelib

private def pool : Capacity Nat := ⟨7,(· + 1)⟩
private def spans : List (Booking Bool Nat) :=
  [⟨true,3,⟨9,14,by decide⟩⟩,⟨true,3,⟨1,4,by decide⟩⟩,⟨true,3,⟨2,6,by decide⟩⟩,
   ⟨true,2,⟨4,9,by decide⟩⟩,⟨true,2,⟨10,12,by decide⟩⟩,⟨false,99,⟨0,100,by decide⟩⟩]

#guard Capacity.peakBy true spans pool.sharedLoad == 7
#guard Capacity.peakTimeBy true spans pool.sharedLoad == 4
#guard Capacity.peakBy false spans pool.sharedLoad == 100
#guard Capacity.peakTimeBy true [] pool.sharedLoad == 0
#guard Capacity.peakBy true [] pool.sharedLoad == 0
#guard Capacity.peakTimeBy true spans (fun _ => 0) == 0
-- A custom score can peak on release rather than on acquisition.
#guard Capacity.peakTimeBy true spans (fun xs => if xs == [2] then 1 else 0) == 6

private def distant : List (Booking Bool Nat) :=
  [⟨true,4,⟨0,10^30,by decide⟩⟩,⟨true,5,⟨10^30,10^30+1,by decide⟩⟩]
#guard Capacity.peakTimeBy true distant pool.sharedLoad == 10^30
#guard Capacity.peakBy true distant pool.sharedLoad == 6

#guard Capacity.acquisitions true spans == [(1,3),(4,2),(9,3),(10,2)]
#guard Capacity.acquisitionCost true spans pool.cost == 14
#guard Capacity.acquisitions false spans == [(0,99)]
#guard Capacity.acquisitions true distant == [(0,4),(10^30,5)]
#guard (Capacity.acquisitions true ([] : List (Booking Bool Nat))).isEmpty

private def splitUse : List (Booking Bool Nat) :=
  [⟨true,3,⟨3,5,by decide⟩⟩,⟨true,3,⟨0,2,by decide⟩⟩,⟨true,3,⟨0,1,by decide⟩⟩]
private def bridge : List (Booking Bool Nat) := [⟨true,3,⟨2,3,by decide⟩⟩]
private def other : List (Booking Bool Nat) := [⟨true,2,⟨0,5,by decide⟩⟩]
private def loads := Assignment.Objective.acquisitions true
  (id : List (Booking Bool Nat) → _) (fun _ => 1)

#guard Capacity.acquisitions true splitUse == [(0,3),(3,3)]
#guard Capacity.acquisitions true (splitUse ++ bridge) == [(0,3)]
#guard Capacity.acquisitions true (splitUse ++ other) == [(0,3),(0,2),(3,3)]
-- An incumbent of two must not prune the split schedule before the bridge is added.
#guard loads.score [splitUse] == 2
#guard loads.bound [splitUse] [[bridge]] == 1
#guard (Assignment.minimizeWith (fun _ _ => true) [[other,splitUse],[bridge]] [] loads).map
  Prod.snd == some 1

-- Only the load at tick zero can be inherited. Duplicates represent one allocation.
#guard Capacity.acquisitionsFrom true splitUse [3,3,8] == [(3,3)]
#guard Capacity.releasesFrom true splitUse [3,3,8,8] == [(0,8),(2,3),(5,3)]
#guard Capacity.acquisitionCostFrom true splitUse [3] pool.cost == 4
#guard Capacity.acquisitionsFrom true (splitUse ++ bridge) [3] == []
#guard Capacity.releasesFrom true (splitUse ++ bridge) [3] == [(5,3)]
#guard Capacity.releasesFrom true distant [4,5] == [(0,5),(10^30,4),(10^30+1,5)]
#guard Capacity.acquisitionsFrom true distant [4,5] == [(10^30,5)]
#guard Capacity.releasesFrom false spans [99,2] == [(0,2),(100,99)]
#guard Capacity.releasesFrom true [] [2,2,3] == [(0,2),(0,3)]

private def rolling (width : Nat) :=
  Capacity.acquisitionWindows true splitUse [] width

-- The load at zero drops out of a three-tick budget just as the reload starts.
#guard pool.peak true (rolling 0) == 0
#guard pool.peak true (rolling 3) == 4
#guard pool.peak true (rolling 4) == 8
#guard pool.peakTime true (rolling 4) == 3
#guard (pool.overloadWindows true (rolling 4)).map
  (fun (p : Window × List Nat) => (p.1.start,p.1.stop,p.2)) == [(3,4,[3,3])]
#guard pool.peak true (Capacity.acquisitionWindows true splitUse [3] 4) == 4
#guard pool.peak true (Capacity.acquisitionWindows true distant [] (10^30)) == 6
#guard pool.peak true (Capacity.acquisitionWindows true distant [] (10^30+1)) == 11

private def burst := Assignment.Objective.peakAcquisitions true
  (id : List (Booking Bool Nat) → _) [] 4 pool.cost
#guard burst.bound [splitUse] [[bridge]] == 4
#guard burst.score [splitUse] == 8
#guard burst.score [splitUse,bridge] == 4

-- Scene cuts must preserve costs even after the corresponding key leaves memory.
private def history := (LoadBudget.start true 4 [8]).advance splitUse 3
#guard history.initial == []
#guard pool.loadAt true history.prior 0 == 4
#guard pool.loadAt true history.prior 1 == 0
#guard pool.peak true (history.windows splitUse) == 8
#guard (history.advance [] 0).initial == history.initial
#guard pool.loadAt true (history.advance [] 0).prior 0 == 4
#guard ((history.advance [] 1).windows []).isEmpty
#guard ((LoadBudget.start true 4 [3]).advance splitUse 1).prior.isEmpty
#guard pool.loadAt true ((LoadBudget.start true (10^30+1) []).advance distant (10^30)).prior 0 == 5

-- Compare a continuous scene against the same schedule split at two arbitrary cuts.
private def checkCuts (width : Nat) :=
  let base := LoadBudget.start true width [3,2]
  let bs := splitUse ++ spans ++ other
  let continuous := base.windows bs
  (List.range 16).all fun a =>
    let next := base.advance bs a
    (List.range 7).all fun b =>
      let last := next.advance (Booking.suffixAt a bs) b
      let rest := Booking.suffixAt (a+b) bs
      let windows := last.windows rest
      let objective := Assignment.Objective.peakAcquisitionsWithHistory
        (id : List (Booking Bool Nat) → _) last pool.cost
      let costs := (List.range 24).map fun t =>
        pool.loadAt true continuous (a+b+t)
      objective.score [rest] == costs.max?.getD 0 &&
        (List.range 24).all fun t => pool.loadAt true windows t == costs[t]!

example : [0,1,2,4,8].all checkCuts = true := by native_decide

#guard pool.peakAfter true spans 11 == 7
#guard pool.peakTimeAfter true spans 11 == 11
#guard pool.peakTimeAfter true spans 6 == 10
#guard pool.peakTimeAfter true spans 14 == 14
#guard pool.peakAfter true spans 14 == 0
#guard pool.peakTimeAfter true distant (10^30-1) == 10^30
#guard pool.peakTimeAfter true [] 19 == 19
#guard Capacity.activeAt true (Booking.suffixAt 2 splitUse) 0 == []
#guard Capacity.activeAt true (Booking.suffixAt 3 splitUse) 0 == [3]

private def outgoing : List (Booking Bool Nat) :=
  [⟨true,3,⟨0,1,by decide⟩⟩,⟨true,3,⟨5,6,by decide⟩⟩]
private def incoming : List (Booking Bool Nat) := [⟨true,4,⟨0,2,by decide⟩⟩]
private def budget : LoadBudget Bool Nat := .start true 4

example (lo hi : Nat) : budget.earliestTransition? outgoing incoming pool lo hi =
    budget.earliestTransition outgoing incoming pool lo hi := rfl

#guard budget.earliestTransition? outgoing incoming pool 5 5 == some 5
#guard budget.earliestTransition? outgoing incoming pool 3 2 == none
#guard budget.earliestTransition outgoing incoming pool 0 10 == some 0
#guard budget.earliestTransition outgoing incoming pool 1 10 == some 4
#guard budget.earliestTransition outgoing incoming pool 6 8 == none
#guard budget.earliestTransition outgoing incoming pool 6 9 == some 9
#guard budget.earliestTransition outgoing incoming pool 5 5 == some 5
#guard budget.earliestTransition outgoing incoming pool 3 2 == none
#guard budget.earliestTransition (outgoing ++ incoming) [] pool 1 10 == none
#guard (LoadBudget.start true (10^30) []).earliestTransition
  other incoming pool 1 (10^60) == some (10^30)

private def graphics := budget.transitionRule outgoing incoming pool
private def audio := (LoadBudget.start () 6 ([] : List String)).transitionRule
  [⟨(),"menu",⟨0,1,by decide⟩⟩] [⟨(),"level",⟨0,2,by decide⟩⟩] ⟨1,fun _ => 1⟩
private def cue := TransitionRule.during [⟨1,8,by decide⟩,⟨10,12,by decide⟩]
private def rule : Nat → TransitionRule
  | 0 => graphics
  | 1 => audio
  | _ => cue

#guard graphics.earliest? 1 12 == some 4
#guard audio.earliest? 1 12 == some 6
#guard (TransitionRule.all [graphics,audio]).earliest? 1 12 == some 9
#guard (TransitionRule.all [graphics,audio,cue]).earliest? 1 12 == some 10
#guard (TransitionRule.all []).earliest? 5 6 == some 5
#guard (TransitionRule.during []).earliest? 5 6 == none
#guard cue.earliest? 8 9 == none
#guard (TransitionRule.during [⟨10^30,10^30+1,by decide⟩]).earliest? 0 (10^60) == some (10^30)

private def result (lo hi : Nat) (items : List Nat) : List Nat × Option Nat :=
  match TransitionRule.resolve rule lo hi items with
  | .ok t => ([],some t)
  | .error failed => (failed,none)

#guard result 1 8 [2,0,1] == ([0,1],none)
#guard result 1 9 [2,0,1] == ([2,0,1],none)
#guard result 1 10 [2,0,1] == ([],some 10)
#guard result 1 8 [0,1,0] == ([1,0],none) || result 1 8 [0,1,0] == ([0,1],none)
#guard result 2 1 [0,1] == ([],none)
#guard result 4 4 [] == ([],some 4)

private def compareJoint (lo hi : Nat) (items : List Nat) :=
  let first := fun xs : List Nat =>
    (List.range (hi+1)).find? fun t => lo ≤ t && xs.all fun x => (rule x).test t
  match TransitionRule.resolve rule lo hi items with
  | .ok t => first items == some t
  | .error failed => (first items).isNone && (first failed).isNone &&
      (List.range failed.length).all fun i => (first (failed.eraseIdx i)).isSome

example : (List.range 13).all (fun lo => (List.range 13).all fun hi =>
    [[0,1],[1,2,0],[2,1,2,0],[]].all (compareJoint lo hi)) = true := by native_decide

private def preferred (lo hi : Nat) (price : Nat → Nat) (hard soft : List Nat) :=
  match TransitionRule.prefer rule lo hi price hard soft with
  | .error core => (core,none)
  | .ok out => ([],some out)

-- With the cue required, preferring graphics over audio changes the selected cut.
#guard preferred 1 8 (fun _ => 1) [2] [1,0] == ([],some ⟨4,[1],1⟩)
#guard preferred 1 8 (·+1) [2] [1,0] == ([],some ⟨6,[0],1⟩)
#guard preferred 1 8 (fun _ => 0) [2] [1,0,1] == ([],some ⟨1,[1,0,1],0⟩)
#guard preferred 1 8 (fun _ => 1) [0,1] [2] == ([0,1],none)
#guard preferred 1 8 (fun _ => 1) [2] [] == ([],some ⟨1,[],0⟩)
#guard preferred 1 8 (fun _ => 1) [2] [0,1,1] == ([],some ⟨6,[0],1⟩)
#guard preferred 1 8 (fun _ => 10^30) [2] [0,1] == ([],some ⟨4,[1],10^30⟩)
#guard preferred 3 2 (·+1) [2] [] == ([],none)
#guard (TransitionRule.withinPenalty [(audio,2),(graphics,1)] 1).earliest? 1 8 == some 6

#guard TransitionRule.tradeoffs rule 1 12 (·+1) [] [0,1,2] ==
  [⟨1,[0,1],3⟩,⟨4,[1],2⟩,⟨6,[0],1⟩,⟨10,[],0⟩]
#guard TransitionRule.tradeoffs rule 1 8 (·+1) [0,1] [2] == []
#guard TransitionRule.tradeoffs rule 1 8 (fun _ => 0) [2] [1,0,1] == [⟨1,[1,0,1],0⟩]
#guard TransitionRule.tradeoffs rule 1 8 (fun _ => 1) [2] [1,0,1] ==
  [⟨1,[1,0,1],3⟩,⟨4,[1,1],2⟩,⟨6,[0],1⟩]
#guard TransitionRule.tradeoffs rule 1 8 (fun _ => 1) [2] [1,0] ==
  [⟨1,[1,0],2⟩,⟨4,[1],1⟩]
#guard TransitionRule.tradeoffs rule 2 1 (·+1) [] [] == []
#guard TransitionRule.tradeoffs rule 5 5 (·+1) [] [] == [⟨5,[],0⟩]
#guard TransitionRule.tradeoffs
  (fun n : Nat => .during [⟨n,n+1,by omega⟩]) 0 (10^60) (fun _ => 10^40) [] [10^30] ==
  [⟨0,[10^30],10^40⟩,⟨10^30,[],0⟩]

private def comparePreferred (lo hi : Nat) (hard soft : List Nat) :=
  let price := fun x : Nat => x % 3
  let cuts := (List.range (hi+1)).filter fun t => lo ≤ t && hard.all fun x => (rule x).test t
  let choices := cuts.map fun t =>
    let missed := soft.filter fun x => !(rule x).test t
    TransitionRule.Choice.mk t missed (missed.map price).sum
  let expected := choices.filter fun x => choices.all fun y =>
    y.tick ≥ x.tick || x.total < y.total
  (preferred lo hi price hard soft).2 == (choices.mergeSort (fun a b => a.total ≤ b.total)).head? &&
    TransitionRule.tradeoffs rule lo hi price hard soft == expected

example : (List.range 13).all (fun lo => (List.range 13).all fun hi =>
    [([], [0,1,2]), ([0],[1,2,1]), ([1,2],[0]), ([2],[0,1]), ([0,1,2],[])].all
      fun p => comparePreferred lo hi p.1 p.2) = true := by native_decide

private def compareCuts (width : Nat) (initial : List Nat) (limit : Nat) :=
  let base := LoadBudget.start true width initial
  let old := splitUse ++ spans
  let fresh := other ++ splitUse
  let c := {pool with limit}
  let passes := fun cut =>
    let next := base.advance old cut
    (List.range cut).all (fun t => c.loadAt true (base.windows old) t ≤ limit) &&
      (List.range 18).all (fun t => c.loadAt true (next.windows fresh) t ≤ limit)
  [0,1,3,5,9,14].all fun lo =>
    base.earliestTransition old fresh c lo 16 ==
      (List.range 17).find? fun t => lo ≤ t && passes t

example : [0,1,2,4,8].all (fun width => [[],[3],[2,3]].all (fun initial =>
    (List.range 13).all (compareCuts width initial))) = true := by native_decide

private def report (limit : Nat) (bs : List (Booking Bool Nat)) :=
  (({pool with limit} : Capacity Nat).sharedOverloadWindows true bs).map fun (p : Window × List Nat) =>
    (p.1.start,p.1.stop,p.2)

-- Two references to key 3 cost four units together during [2,4).
#guard report 7 spans == []
#guard report 6 spans == [(4,6,[3,2]),(10,12,[3,2])]
#guard report 3 spans == [(1,2,[3]),(2,4,[3]),(4,6,[3,2]),
  (9,10,[3]),(10,12,[3,2]),(12,14,[3])]
#guard report 5 distant == [(10^30,10^30+1,[5])]
#guard report 0 [] == []

#guard Capacity.integralBy true spans 0 pool.sharedLoad == 0
#guard Capacity.integralBy true spans 4 pool.sharedLoad == 12
#guard Capacity.integralBy true spans 5 pool.sharedLoad == 19
#guard Capacity.integralBy true spans 20 pool.sharedLoad == 61
#guard Capacity.integralBy true spans 20 pool.load == 69
#guard Capacity.integralBy true distant (10^30 + 1) pool.sharedLoad == 5 * 10^30 + 6
#guard Capacity.integralBy true ([] : List (Booking Bool Nat)) 17 (fun _ => 2) == 34
#guard Capacity.integralBy true spans 20 (fun xs => if xs.isEmpty then 1 else 0) == 7

private def schedule (a : Nat × Nat) : List (Booking Bool Nat) :=
  [⟨true,a.2,⟨a.1,a.1+2,by omega⟩⟩,⟨true,3,⟨a.2,a.2+1,by omega⟩⟩,
   ⟨false,100,⟨0,10,by decide⟩⟩]

private def objective := Assignment.Objective.peakShared true schedule pool.cost

-- Scan every tick, checking each key independently across the three slots.
private def used (choices : List (Nat × Nat)) (t k : Nat) :=
  choices.any fun (s,i) =>
    (k == i && s ≤ t && t < s+2) || (k == 3 && i == t)

private def load (choices : List (Nat × Nat)) (t : Nat) :=
  (((List.range 4).filter (used choices t)).map (· + 1)).sum

private def costsAt (xs : List (Nat × Nat)) (initial : List Nat) (t : Nat) :=
  let before := fun k => if t == 0 then initial.contains k else used xs (t-1) k
  (((List.range 4).filter fun k => used xs t k && !before k).map pool.cost).sum

private def loadCost (xs : List (Nat × Nat)) (initial : List Nat) :=
  ((List.range 5).map (costsAt xs initial)).sum

private def rollingPeak (xs : List (Nat × Nat)) (initial : List Nat) (width : Nat) :=
  let costs := (List.range 5).map (costsAt xs initial)
  ((List.range 5).map fun t => ((costs.drop t).take width).sum).max?.getD 0

private def compareAll (mask : Nat) :=
  let slots := List.range 3
  let allowed := fun s => slots.filter fun i => mask.testBit (3*s+i)
  let triples := (allowed 0).flatMap fun i => (allowed 1).flatMap fun j =>
    (allowed 2).map fun k => [(0,i),(1,j),(2,k)]
  let valid := triples.filter fun xs => xs[0]!.2 != xs[1]!.2
  let scored := valid.map fun xs => (xs,((List.range 5).map (load xs)).max?.getD 0)
  let expected := (scored.mergeSort (fun a b => a.2 ≤ b.2)).head?
  let rows := slots.map fun s => (allowed s).map (s,·)
  let result := Assignment.minimizeWith
    (fun a b => a.1 != 0 || b.1 != 1 || a.2 != b.2) rows [] objective
  let priced := Assignment.Objective.additive (fun x : Nat × Nat => 2-x.2)
  let best := fun (limit : Nat) =>
    let feasible := scored.filter (fun x => x.2 ≤ limit && (x.1.map Prod.snd).sum ≤ 4)
    let costs := feasible.map fun (xs,_) => (xs,6-(xs.map Prod.snd).sum)
    let cheapest := (costs.mergeSort (fun a b => a.2 ≤ b.2)).head?
    let found := Assignment.minimizeWithin
      (fun a b => a.1 != 0 || b.1 != 1 || a.2 != b.2) rows []
      [⟨objective,limit⟩,⟨.additive Prod.snd,4⟩] priced
    let totals := feasible.map fun (xs,_) => (xs,((List.range 5).map (load xs)).sum)
    let shortest := (totals.mergeSort (fun a b => a.2 ≤ b.2)).head?
    let optimal := Assignment.minimizeWithin
      (fun a b => a.1 != 0 || b.1 != 1 || a.2 != b.2) rows []
      [⟨objective,limit⟩,⟨.additive Prod.snd,4⟩]
      (.totalShared true schedule pool.cost 5)
    let checkLoads := fun (cost : List (Nat × Nat) → Nat) goal =>
      let loadsByCost := feasible.map fun (xs,_) => (xs,cost xs)
      let bestLoads := (loadsByCost.mergeSort (fun a b => a.2 ≤ b.2)).head?
      let selected := Assignment.minimizeWithin
        (fun a b => a.1 != 0 || b.1 != 1 || a.2 != b.2) rows []
        [⟨objective,limit⟩,⟨.additive Prod.snd,4⟩] goal
      bestLoads == selected
    cheapest == found && shortest == optimal &&
      checkLoads (fun xs => loadCost xs []) (.acquisitions true schedule pool.cost) &&
      checkLoads (fun xs => loadCost xs [0,3]) (.acquisitionsFrom true schedule [0,3] pool.cost) &&
      checkLoads (fun xs => rollingPeak xs [] 1) (.peakAcquisitions true schedule [] 1 pool.cost) &&
      checkLoads (fun xs => rollingPeak xs [0,3] 3)
        (.peakAcquisitions true schedule [0,3] 3 pool.cost)
  expected == result && [5,7,9,10].all best

example : (List.range 512).all compareAll = true := by native_decide

end GamelibTest.Residency
