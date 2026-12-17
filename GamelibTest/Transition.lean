import Gamelib.Time.Capacity.Limits
import Gamelib.Time.Preparation
import Gamelib.Time.Transition

namespace GamelibTest.Transition
open Gamelib

private def longest (r : TransitionRule) (lo hi : Nat) :=
  (r.longestWindow? lo hi).map fun w => (w.start,w.stop)

private def cue := TransitionRule.during
  [⟨9,11,by decide⟩,⟨3,5,by decide⟩,⟨2,4,by decide⟩,⟨11,12,by decide⟩]

private def pairs : EventGrid where
  due i := 3 * (i / 2)
  firstIndex t := 2 * ((t + 2) / 3)
  firstIndex_le_iff t i := by omega

#guard pairs.indices 3 6 == [2,3]
#guard pairs.indices 6 3 == []
#guard cue.earliestOnEvents? pairs 3 3 == some 3
#guard cue.earliestOnEvents? pairs 4 8 == none
#guard cue.earliestOnEvents? pairs 9 8 == none
#guard cue.earliestOnEvents? pairs 4 9 == some 9

example (r : TransitionRule) (c : Cycle) (lo hi : Nat) :
    r.earliestOn? c lo hi =
      if c.before lo < c.count hi then
        ((r.onCycle c).earliest? (c.before lo) (c.count hi - 1)).map c.due
      else none := rfl

#guard cue.firstFailure? 2 == some 5
#guard cue.firstFailure? 7 == some 7
#guard cue.firstFailure? 9 == some 12
#guard cue.test 4 && cue.test 9 && !(cue.tolerate 5).test 4
#guard (cue.tolerate 2).earliest? 3 9 == some 9
#guard longest cue 0 20 == some (2,5)
#guard longest cue 3 20 == some (9,12)
#guard longest cue 4 4 == some (4,5)
#guard longest cue 5 8 == none
#guard longest cue 5 4 == none
#guard (TransitionRule.all []).firstFailure? 0 == none
#guard longest (.all []) 0 (10^60) == some (0,10^60+1)
#guard longest (.during [⟨10^30,10^40,by decide⟩]) 0 (10^60) == some (10^30,10^40)

private def checkMask (mask : Nat) :=
  let ticks := List.range 8
  let r := TransitionRule.during (((ticks.filter mask.testBit).map fun t =>
    (⟨t,t+1,by omega⟩ : Window)).reverse)
  let passes := fun start d => (List.range (d+1)).all fun i => mask.testBit (start+i)
  let correct := ticks.all fun start =>
    r.firstFailure? start == (List.range 9).find? (fun t => start ≤ t && !mask.testBit t) &&
    ticks.all fun d => (r.tolerate d).test start == passes start d
  correct && ticks.all fun lo => ticks.all fun hi =>
    let options := ticks.flatMap fun s =>
      ((ticks.filter fun d => lo ≤ s && s+d ≤ hi && passes s d).map fun d => (s,s+d+1))
    let sorted := options.mergeSort fun a b => a.2-a.1 ≥ b.2-b.1
    longest r lo hi == sorted.head?

example : (List.range 256).all checkMask = true := by native_decide

-- The graphics pool fits at 4 and 9 but exceeds the cap at 6, 7 and 8.
private def graphics := (LoadBudget.start () 4 ([] : List Nat)).transitionRule
  [⟨(),0,⟨0,1,by decide⟩⟩,⟨(),0,⟨5,6,by decide⟩⟩]
  [⟨(),1,⟨0,2,by decide⟩⟩] ⟨7,fun key => if key == 0 then 4 else 5⟩

#guard graphics.firstFailure? 4 == some 6
#guard graphics.firstFailure? 9 == none
#guard (graphics.tolerate 1).earliest? 1 10 == some 4
#guard (graphics.tolerate 2).earliest? 1 10 == some 9
#guard longest graphics 1 11 == some (9,12)

private def bell : Cycle := ⟨1,4,by decide⟩
private def tap : Cycle := ⟨3,6,by decide⟩

#guard graphics.earliestOn? bell 1 20 == some 5
#guard (graphics.tolerate 1).earliestOn? bell 1 20 == some 9
#guard (graphics.onCycle bell).earliest? 0 4 == some 1
#guard graphics.earliestOn? bell 5 5 == some 5
#guard graphics.earliestOn? bell 6 8 == none
#guard graphics.earliestOn? bell 0 0 == none
#guard graphics.earliestOn? bell 9 5 == none
#guard graphics.earliestAligned? [bell,tap] 1 20 == some 9
#guard graphics.earliestAligned? [bell,tap] 10 21 == some 21
#guard graphics.earliestAligned? [bell,⟨0,2,by decide⟩] 0 (10^60) == none
#guard graphics.earliestAligned? [] 1 20 == some 4
#guard graphics.earliestAligned? [bell,bell] 1 20 == some 5
#guard graphics.earliestOn? ⟨3,10^24,by decide⟩ (10^48) (10^60) == some (10^48+3)

private def cycles := (List.range 4).flatMap fun start =>
  (List.range 4).map fun p => Cycle.mk start (p+1) (by omega)

-- Enumerate occurrences directly so the comparison does not depend on division
-- or the common-cycle implementation.
private def compareCycles (a b : Cycle) :=
  let ticks := List.range 26
  let left := ticks.map a.due
  let right := ticks.map b.due
  let rule := TransitionRule.during
    [⟨0,2,by decide⟩,⟨4,7,by decide⟩,⟨10,16,by decide⟩,⟨20,25,by decide⟩]
  [(0,25),(1,3),(3,10),(6,18),(12,12),(21,25),(23,15)].all fun (lo,hi) =>
    let allowed := ticks.filter fun t => lo ≤ t && t ≤ hi && rule.test t && left.contains t
    rule.earliestOn? a lo hi == allowed.head? &&
      rule.earliestAligned? [a,b] lo hi == allowed.find? right.contains

example : cycles.all (fun a => cycles.all (compareCycles a)) = true := by native_decide

-- Request windows use their own clock bounds. Only the cut must be on the beat.
#guard decide (bell.Occurs 1)
#guard !decide ((Cycle.mk 5 4 (by decide)).Occurs 1)
#guard decide (cue.ValidPlan graphics ⟨5,5,by decide⟩ [bell,tap] 9 9 ⟨4,9⟩)
#guard !decide (cue.ValidPlan graphics ⟨5,5,by decide⟩ [bell,tap] 9 9 ⟨3,9⟩)
#guard !decide (cue.ValidPlan graphics ⟨5,5,by decide⟩ [⟨0,2,by decide⟩] 9 9 ⟨4,9⟩)
#guard cue.plan? graphics ⟨5,5,by decide⟩ [bell,tap] 9 9 == some ⟨4,9⟩
#guard cue.plan? graphics ⟨5,8,by decide⟩ [bell,tap] 9 9 == some ⟨2,9⟩
#guard cue.plan? graphics ⟨1,4,by decide⟩ [bell,tap] 9 9 == none
#guard cue.plan? graphics ⟨0,0,by decide⟩ [bell,tap] 1 20 == some ⟨9,9⟩
#guard cue.plan? graphics ⟨0,2,by decide⟩ [] 1 20 == some ⟨2,4⟩
#guard cue.plan? graphics ⟨1,2,by decide⟩ [] 8 7 == none
#guard (TransitionRule.all []).requestFor? ⟨3,8,by decide⟩ 2 == none
#guard (TransitionRule.all []).requestFor? ⟨3,8,by decide⟩ 3 == some 0
#guard cue.plan? graphics ⟨10^30,10^30,by decide⟩ [⟨2,10,by decide⟩] 0 (10^60) ==
  some ⟨2,10^30+2⟩

private def checkPlan (c : Cycle) (lead : Interval Nat) :=
  let times := List.range 21
  let beats := times.map c.due
  let pairs := times.flatMap fun t =>
    (times.filter fun r =>
      cue.test r && graphics.test t && beats.contains t &&
      r+lead.first ≤ t && t ≤ r+lead.last).map fun r => TransitionRule.Plan.mk r t
  [(0,20),(0,3),(4,9),(9,9),(8,16),(13,20),(20,1)].all fun (lo,hi) =>
    cue.plan? graphics lead [c] lo hi ==
      pairs.find? fun p => lo ≤ p.cut && p.cut ≤ hi

example : cycles.all (fun c => (List.range 6).all fun n =>
    (List.range 6).all fun d => checkPlan c ⟨n,n+d,by omega⟩) = true := by native_decide

private def variableTime : Interval Nat := ⟨2,4,by decide⟩

-- The last request before the beat at 9 is at tick 4. Even the slowest
-- preparation then finishes a tick early.
#guard decide (cue.Buffered graphics variableTime [bell,tap] 9 9 3 ⟨4,9⟩)
#guard !decide (cue.Buffered graphics variableTime [bell,tap] 9 9 2 ⟨4,9⟩)
#guard cue.bufferedPlan? graphics variableTime [bell,tap] 1 10 2 == none
#guard cue.bufferedPlan? graphics variableTime [bell,tap] 1 10 4 == some ⟨3,9⟩
#guard cue.minimumHold? graphics variableTime [bell,tap] 1 10 == some (3,⟨4,9⟩)
#guard (List.range' 2 3).map (TransitionRule.Plan.mk 4 9).waitAfter == [3,2,1]
#guard cue.minimumHold? graphics ⟨5,5,by decide⟩ [bell,tap] 1 10 == some (0,⟨4,9⟩)
#guard cue.minimumHold? graphics ⟨8,9,by decide⟩ [bell,tap] 1 10 == none
#guard cue.minimumHold? graphics variableTime [] 7 6 == none
#guard cue.minimumHold? graphics variableTime [bell,⟨0,2,by decide⟩] 0 40 == none
#guard (TransitionRule.all []).minimumHold? (.all []) ⟨0,0,by decide⟩ [] 0 0 == some (0,⟨0,0⟩)
#guard cue.minimumHold? graphics ⟨0,10^30,by decide⟩ [] 0 (10^60) ==
  some (10^30,⟨2,10^30+2⟩)

private def checkBuffered (c : Cycle) (duration : Interval Nat) :=
  let times := List.range 21
  let beats := times.map c.due
  let lengths := List.range' duration.first (duration.last-duration.first+1)
  let plans := times.flatMap fun t =>
    if graphics.test t && beats.contains t then
      times.filterMap fun r =>
        if cue.test r && lengths.all (fun d => r+d ≤ t) then
          let waits := lengths.map fun d => t-(r+d)
          some (waits.max?.getD 0,TransitionRule.Plan.mk r t)
        else none
    else []
  [(0,20),(4,9),(9,9),(10,17)].all fun (lo,hi) =>
    let feasible := plans.filter fun p => lo ≤ p.2.cut && p.2.cut ≤ hi
    let best := (feasible.mergeSort fun a b => a.1 ≤ b.1).head?
    cue.minimumHold? graphics duration [c] lo hi == best &&
      [0,1,3,6,20].all fun hold =>
        cue.bufferedPlan? graphics duration [c] lo hi hold ==
          (feasible.find? (fun p => p.1 ≤ hold)).map Prod.snd

example : cycles.all (fun c => (List.range 4).all fun n =>
    (List.range 4).all fun d => checkBuffered c ⟨n,n+d,by omega⟩) = true := by native_decide

private def memory : Capacity Nat := ⟨7,(·+1)⟩
private def resident : List (Booking Bool Nat) :=
  [⟨true,4,⟨5,6,by decide⟩⟩,⟨true,3,⟨6,8,by decide⟩⟩,
   ⟨true,4,⟨9,11,by decide⟩⟩,⟨false,20,⟨0,20,by decide⟩⟩]
private def storage := memory.roomFor true resident [3,3]
private def held := (TransitionRule.Plan.mk 4 9).reserve true [3] 2

#guard cue.storedPlan? graphics storage variableTime [bell,tap] 1 10 4 == some ⟨4,9⟩
#guard cue.storedPlan? graphics storage variableTime [bell,tap] 1 10 2 == none
#guard (memory.sharedOverloadWindows true (resident ++ held)).isEmpty
#guard !(memory.sharedOverloadWindows true
  (resident ++ (TransitionRule.Plan.mk 3 9).reserve true [3] 2)).isEmpty
#guard cue.storedPlan? graphics (.during []) ⟨5,5,by decide⟩ [bell,tap] 1 10 0 == some ⟨4,9⟩
#guard cue.storedPlan? graphics (.during []) variableTime [bell,tap] 1 10 4 == none
#guard ((TransitionRule.Plan.mk 4 9).reserve true [3] 5).isEmpty

private def checkStorage (c : Cycle) (duration : Interval Nat) (room : TransitionRule) :=
  let times := List.range 16
  let beats := times.map c.due
  let lengths := List.range' duration.first (duration.last-duration.first+1)
  let pairs := times.flatMap fun t =>
    if graphics.test t && beats.contains t then
      times.filterMap fun r =>
        if cue.test r && lengths.all (fun d =>
            r+d ≤ t && (List.range' (r+d) (t-(r+d))).all room.test) then
          some (TransitionRule.Plan.mk r t)
        else none
    else []
  [0,2,5,15].all fun hold =>
    cue.storedPlan? graphics room duration [c] 0 15 hold ==
      pairs.find? fun p => lengths.all fun d => p.cut ≤ p.request+d+hold

example : cycles.all (fun c => (List.range 4).all fun n =>
    (List.range 4).all fun d => [storage,cue,.all [],.during []].all
      (checkStorage c ⟨n,n+d,by omega⟩)) = true := by native_decide

private def phases : TransitionRule.Resources Nat :=
  { preparing := [2], waiting := [3], playing := [4], playTicks := 3 }

private def phasePlan (use : TransitionRule.Resources Nat) (limit : Nat) :=
  use.plan? true resident ⟨limit,memory.cost⟩ cue graphics variableTime [bell,tap] 1 10 4

#guard decide (phases.Fits true resident ⟨8,memory.cost⟩ cue graphics variableTime
  [bell,tap] 1 10 4 ⟨4,9⟩)
#guard !decide (phases.Fits true resident memory cue graphics variableTime [bell,tap] 1 10 4 ⟨4,9⟩)
#guard !decide (phases.Fits true resident ⟨8,memory.cost⟩ cue graphics variableTime
  [bell,tap] 10 1 4 ⟨4,9⟩)
#guard phasePlan phases 8 == some ⟨4,9⟩
#guard phasePlan phases 7 == none
#guard phasePlan {phases with preparing := []} 7 == some ⟨4,9⟩
#guard phasePlan {phases with playing := [3]} 8 == none
#guard phasePlan {phases with playing := [3], playTicks := 0} 8 == some ⟨4,9⟩
#guard phasePlan {} 4 == none
#guard phasePlan {} 5 == some ⟨3,9⟩

#guard phases.requiredLimit true resident variableTime memory.cost ⟨3,9⟩ == 9
#guard phases.requiredLimit true resident variableTime memory.cost ⟨4,9⟩ == 8
#guard phases.minimumLimit? true resident cue graphics variableTime [bell,tap] 1 10 4
  memory.cost == some (8,⟨4,9⟩)
#guard phases.minimumLimit? true resident cue graphics variableTime [bell,tap] 1 10 1
  memory.cost == none
#guard phases.minimumLimit? true [] cue graphics variableTime [bell,tap] 1 10 4
  (fun _ => 0) == some (0,⟨3,9⟩)

#guard phases.peakReport true resident variableTime memory.cost ⟨3,9⟩ =
  ⟨2,5,[4,3],9⟩
#guard phases.peakReport true resident variableTime memory.cost ⟨4,9⟩ =
  ⟨2,5,[4,2],8⟩
#guard phases.peakReport true resident variableTime (fun _ => 0) ⟨4,9⟩ =
  ⟨2,0,[],0⟩

-- An early excess can precede a larger peak. At tick 5 both endpoints fail,
-- but only the longer preparation still holds the staging buffer.
#guard phases.firstOverload? true resident variableTime ⟨2,memory.cost⟩ ⟨3,9⟩ ==
  some ⟨2,3,[2]⟩
#guard phases.firstOverload? true resident variableTime memory ⟨3,9⟩ ==
  some ⟨2,5,[4,3]⟩
private def overloadTick :=
  (phases.firstOverload? true resident variableTime memory ⟨3,9⟩).map (·.tick)

#guard !overloadTick.any (· < 5)
#guard overloadTick.any (· ≤ 5)

example (stop : Nat) :
    overloadTick.any (· < stop) ↔ ∃ t < stop, ∃ d, variableTime.contains d ∧
      memory.limit < memory.sharedLoad
        (Capacity.activeAt true (resident ++ phases.bookings true ⟨3,9⟩ d) t) :=
  (phases.firstOverload_first true resident variableTime memory ⟨3,9⟩ (by decide)).before stop

#guard phases.firstOverload? true resident variableTime ⟨9,memory.cost⟩ ⟨3,9⟩ == none
#guard phases.firstFailure? true resident variableTime (fun ks => !(ks.contains 4 && ks.contains 2))
    ⟨3,9⟩ == some ⟨4,5,[4,2]⟩
#guard phases.firstFailure? true resident variableTime (fun ks => !ks.isEmpty)
    ⟨3,9⟩ == some ⟨2,0,[]⟩
#guard phases.firstOverload? true resident ⟨0,0,by decide⟩ ⟨4,memory.cost⟩ ⟨9,9⟩ ==
  some ⟨0,5,[4]⟩
#guard phases.firstOverload? true [⟨true,4,⟨9,10,by decide⟩⟩] ⟨0,0,by decide⟩
    ⟨4,memory.cost⟩ ⟨9,9⟩ == some ⟨0,9,[4,4]⟩
#guard phases.firstOverload? true [⟨true,4,⟨9,10,by decide⟩⟩] ⟨0,0,by decide⟩
    ⟨5,memory.cost⟩ ⟨9,9⟩ == none
#guard phases.firstOverload? true [] ⟨1,10^30,by decide⟩ ⟨4,memory.cost⟩ ⟨0,10^30⟩ ==
  some ⟨1,10^30,[4]⟩

-- Both schedules peak at nine. The long preparation hits nine three ticks earlier.
private def tied : TransitionRule.Resources Nat := { preparing := [4,4], waiting := [3] }
#guard tied.peakReport true [⟨true,3,⟨2,3,by decide⟩⟩,⟨true,4,⟨5,6,by decide⟩⟩]
  ⟨1,3,by decide⟩ memory.cost ⟨0,6⟩ = ⟨3,2,[3,4],9⟩

private def phaseKeys := phases.bookings true ⟨4,9⟩ 3
#guard (List.range' 3 10).map (Capacity.activeAt true phaseKeys) ==
  [[],[2],[2],[2],[3],[3],[4],[4],[4],[]]
#guard (phases.bookings true ⟨9,9⟩ 0).length == 1

-- Directly price each possible completion using the background timeline above.
private def checkPhases (c : Cycle) (duration : Interval Nat) :=
  let times := List.range 16
  let beats := times.map c.due
  let lengths := List.range' duration.first (duration.last-duration.first+1)
  let usage := fun r t d u : Nat =>
    let background := if u == 5 || u == 9 || u == 10 then 5
      else if u == 6 || u == 7 then 4 else 0
    let added := if u < r then 0 else if u < r+d then 3 else if u < t then 4
      else if u < t+3 then 5 else 0
    if background == added then added else background + added
  let pairs := times.flatMap fun t =>
    if graphics.test t && beats.contains t then
      (times.filter fun r => cue.test r && lengths.all (fun d => r+d ≤ t)).map fun r =>
        let totals := lengths.flatMap fun d => (List.range 19).map (usage r t d)
        (TransitionRule.Plan.mk r t,totals.max?.getD 0)
    else []
  (pairs.all fun (p,peak) =>
    let report := phases.peakReport true resident duration memory.cost p
    let first := (List.range 19).find? fun u =>
      lengths.any fun d => usage p.request p.cut d u == peak
    phases.requiredLimit true resident duration memory.cost p == peak &&
      report.load == peak && first == some report.tick && lengths.contains report.elapsed &&
      usage p.request p.cut report.elapsed report.tick == peak &&
      (report.keys.map memory.cost).sum == peak &&
      [0,3,4,5,7,8,9].all fun limit =>
        let expected := (List.range 19).find? fun u =>
          lengths.any fun d => limit < usage p.request p.cut d u
        match phases.firstOverload? true resident duration ⟨limit,memory.cost⟩ p with
        | none => expected.isNone
        | some f =>
          let d := if limit < usage p.request p.cut duration.first f.tick then duration.first
                   else duration.last
          expected == some f.tick && f.elapsed == d &&
            memory.sharedLoad f.active == usage p.request p.cut d f.tick) &&
  [0,3,9].all fun hold =>
    let allowed := pairs.filter fun (p,_) => lengths.all fun d => p.cut ≤ p.request+d+hold
    let minimum := (allowed.map Prod.snd).min?
    let best := allowed.find? fun (_,peak) => some peak == minimum
    (phases.minimumLimit? true resident cue graphics duration [c] 0 15 hold memory.cost ==
      best.map Prod.swap) &&
    [4,5,7,8,9].all fun limit =>
      let expected := allowed.find? fun (_,peak) => peak ≤ limit
      phases.plan? true resident ⟨limit,memory.cost⟩ cue graphics duration [c] 0 15 hold ==
        expected.map Prod.fst

example : cycles.all (fun c => (List.range 4).all fun n =>
    (List.range 4).all fun d => checkPhases c ⟨n,n+d,by omega⟩) = true := by native_decide

end GamelibTest.Transition
