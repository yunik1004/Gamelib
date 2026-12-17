import Gamelib.Presentation.Attribution.Cost

namespace GamelibTest.CueCauseRepair
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

private def offset (n : Int) : CuePlan.Offset := ⟨0,1,⟨n,n,by omega⟩⟩

def desired : CuePlan.Offset := ⟨0,1,⟨3,3,by decide⟩⟩
def heard := [bell 11,bell 12]

#guard alerts.minimumCauseSlack 13 heard [desired] == some (2,[(7,0),(8,1)])
#guard alerts.minimumCauseSlackWithin 13 heard [{offset := desired, early := 1, late := 8}] == none
#guard alerts.minimumCauseSlackWithin 13 heard [{offset := desired, early := 2}] ==
  some (2,[(7,0),(8,1)])
#guard alerts.minimumCauseSlack 13 [bell 11 (some 8),bell 12] [desired] ==
  some (4,[(8,1),(7,0)])

#guard alerts.minimumCauseSlack 13 heard [{desired with target := 0}] == none
#guard alerts.minimumCauseSlack 13 [bell 9,bell 12] [desired] == none
#guard alerts.minimumCauseSlack 13 [bell 11] [desired] == none
#guard alerts.minimumCauseSlack 13 heard [offset 1000000000000] ==
  some (999999999999,[(7,0),(8,1)])
#guard alerts.minimumCauseSlackWithin 13 heard [] |>.any (fun result => result.1 == 0)
#guard alerts.minimumCauseSlackWithin 13 heard
  [{offset := offset 3, early := 5},{offset := offset (-1), late := 1}] ==
    some (4,[(8,1),(7,0)])

-- Compare the optimum and the returned witness with both signed lags.
#guard (List.range 9).all fun i => (List.range 6).all fun early => (List.range 6).all fun late =>
  let lag := (i : Int) - 4
  let cost := fun (actual : Int) => (actual - lag).natAbs
  let fits := fun (actual : Int) => lag - early ≤ actual && actual ≤ lag + late
  let best := fun (lags : List Int) => (lags.map cost).min?
  let check := fun (lags : List Int) (result : Option (Nat × List (Nat × Nat))) =>
    result.map Prod.fst == best lags && match result with
    | none => true
    | some (n,xs) =>
      (xs == [(7,0),(8,1)] && lags.contains 1 && n == cost 1) ||
      (xs == [(8,1),(7,0)] && lags.contains (-1) && n == cost (-1))
  check [1,-1] (alerts.minimumCauseSlack 13 heard [offset lag]) &&
    check ([1,-1].filter fits) (alerts.minimumCauseSlackWithin 13 heard
      [{offset := offset lag, early, late}])

def targets : List CuePlan.Offset :=
  [desired,⟨0,1,⟨-1,0,by decide⟩⟩,⟨0,1,⟨0,2,by decide⟩⟩]

#guard (alerts.minimumCauseSlack 13 heard targets).any fun (n,xs) =>
  let changes := CuePlan.causeAdjustments heard targets xs
  n == 2 && changes.map (fun b => (b.early,b.late)) == [(2,0),(0,1),(0,0)] &&
    alerts.explainWith? 13 heard (changes.map CuePlan.OffsetBudget.full) == some xs

#guard let bs : List CuePlan.OffsetBudget :=
    [{offset := desired,early := 4},{offset := offset (-1),late := 1},{offset := desired,early := 6}]
  (alerts.minimumCauseSlackWithin 13 heard bs).any fun (n,xs) =>
    let changes := CuePlan.causeAdjustments heard (bs.map (·.offset)) xs
    n == 4 && changes.map (fun b => (b.early,b.late)) == [(4,0),(0,0),(4,0)] &&
      alerts.explainWith? 13 heard (changes.map CuePlan.OffsetBudget.full) == some xs

private def twice := {alerts with rules :=
  [{alert 7 10 with count := ⟨2,2,by decide⟩},{alert 8 11 with count := ⟨2,2,by decide⟩}]}

-- Every source and target pair contributes a signed gap, even for unsorted traces.
#guard (List.range 3).all fun a => (List.range 3).all fun b =>
  (List.range 3).all fun c => (List.range 3).all fun d =>
    let trace := [bell (11+c) (some 8),bell (10+a) (some 7),bell (10+b) (some 7),bell (11+d) (some 8)]
    let gaps := [a,b].flatMap fun x => [c,d].map fun y => Int.ofNat (11+y) - Int.ofNat (10+x)
    let early := (gaps.map fun gap => (-gap).toNat).max?.getD 0
    let late := (gaps.map fun gap => gap.toNat).max?.getD 0
    (twice.minimumCauseSlack 13 trace [offset 0]).any fun (n,xs) =>
      let changes := CuePlan.causeAdjustments trace [offset 0] xs
      n == max early late && changes.map (fun b => (b.early,b.late)) == [(early,late)] &&
        twice.explainWith? 13 trace (changes.map CuePlan.OffsetBudget.full) == some xs

def simultaneous : CuePlan.Offset := ⟨0,1,⟨0,0,by decide⟩⟩
def prices (_ : CuePlan.Offset) : CuePlan.SlackPrice :=
  { early := .linear 4, late := .linear 1 }

#guard (alerts.repairCausesAtMinimum? prices 13 heard [simultaneous]).any
  fun (n,xs,r) => n == 1 && xs == [(7,0),(8,1)] && r.total == 1 &&
    alerts.explainWith? 13 heard r.repaired == some xs

#guard (alerts.repairCausesWithin? prices 13 heard [{offset := simultaneous,early := 1}]).any
  fun (xs,r) => xs == [(8,1),(7,0)] && r.total == 4

#guard (alerts.repairCausesAtMinimum? prices 13 [bell 11 (some 8),bell 12] [simultaneous]).any
  fun (n,xs,r) => n == 1 && xs == [(8,1),(7,0)] && r.total == 4
#guard (alerts.repairCausesAtMinimum? prices 13 heard [{simultaneous with source := 1}]).isNone
#guard (alerts.repairCausesWithin? prices 13 [bell 10,bell 10] []).isNone

-- The two feasible orders give signed gaps of one tick and minus one tick.
#guard (List.range 5).all fun i => (List.range 4).all fun early =>
  (List.range 4).all fun late => [(0,2),(1,1),(4,1)].all fun (a,b) =>
    let lag := (i : Int) - 2
    let price := fun (_ : CuePlan.Offset) => CuePlan.SlackPrice.mk (.linear a) (.linear b)
    let moves := [(1 : Int),-1].map fun d => ((lag-d).toNat,(d-lag).toNat)
    let cost := fun (e,l) => e*a + l*b
    let bounded := moves.filter fun (e,l) => e ≤ early && l ≤ late
    let peak := ((moves.map fun (e,l) => max e l).min?).getD 0
    let tied := moves.filter fun (e,l) => max e l == peak
    let bs : List CuePlan.OffsetBudget := [⟨offset lag,early,late⟩]
    let actual := alerts.repairCausesWithin? price 13 heard bs
    (actual.map fun (_,r) => r.total) == (bounded.map cost).min? &&
      (alerts.repairCausesAtMinimum? price 13 heard [offset lag]).any fun (n,_,r) =>
        n == peak && some r.total == (tied.map cost).min?

#guard let offsets := List.replicate 100000 desired
  let unit := fun _ : CuePlan.Offset => ({} : CuePlan.SlackPrice)
  CuePlan.totalSlack heard offsets [0,1] == 200000 &&
    CuePlan.slackCost heard offsets unit [0,1] == 200000 &&
    (CuePlan.SlackRepair.ofOwners unit heard offsets [0,1]).total == 200000

end GamelibTest.CueCauseRepair
