import Gamelib.Presentation.ParticleReport

namespace GamelibTest.ParticleReport
open Gamelib Particle

private def rhythm : Window := ⟨2,5,by decide⟩
private def cues : Timeline Nat Bool := [⟨1,false⟩,⟨2,true⟩,⟨2,true⟩,⟨5,false⟩]
private def effects (repeats : Bool) : List (Emitter Nat) :=
  if repeats then
    [{ id := 1, start := 0, lifetime := 4, burst := 1 },
     { id := 0, start := 0, lifetime := 5, burst := 9 },
     { id := 1, start := 1, lifetime := 1, burst := 2 }]
  else [{ id := 2, start := 0, lifetime := 3, burst := 1 }]

#guard firstLoopOverload rhythm cues effects id 3 == some 2
#guard firstLoopOverload rhythm cues effects id 4 == some 3
#guard firstLoopOverload rhythm cues effects id 8 == none
#guard firstLoopOverloadIn rhythm cues effects id ⟨4,6,by decide⟩ 4 == none
#guard firstLoopOverloadIn rhythm cues effects id ⟨4,7,by decide⟩ 4 == some 6
#guard firstLoopOverloadIn rhythm cues effects id ⟨5,6,by decide⟩ 3 == some 5
#guard firstLoopOverloadUntil rhythm cues effects id 2 3 == none
#guard firstLoopOverloadUntil rhythm cues effects id 3 3 == some 2
#guard firstLoopOverloadUntil rhythm cues effects id 0 0 == none
#guard loopOverloadReport rhythm [] effects id 0 == none
#guard loopOverloadReport rhythm cues effects id 3 == some
  ⟨2,[⟨0,⟨1,false⟩,0,2,1,2⟩,⟨1,⟨2,true⟩,0,1,1,1⟩,⟨2,⟨2,true⟩,0,1,1,1⟩]⟩
#guard (loopContributions rhythm cues effects id 3).map
  (fun r => (r.markerIndex,r.templateIndex,r.load)) ==
    [(0,0,2),(1,0,1),(1,2,2),(2,0,1),(2,2,2)]
#guard (loopContributions rhythm cues effects id 5).map Contribution.count == [2,2]

private def replay (cut limit : Nat) :=
  let es := stopAt (trigger effects (rhythm.loopEvents cues 0 24)) cut
  let first := (List.range 24).find? fun t => limit < loadAt es id t
  let report := loopOverloadReportUntil rhythm cues effects id cut limit
  report.map (fun r => (r.tick,r.load)) == first.map fun t => (t,loadAt es id t)

#guard (List.range 16).all fun cut => (List.range 10).all (replay cut)

-- Restrict the observation window independently of the exclusive birth cutoff.
private def replayWindow (cut start width : Nat) :=
  let span : Window := ⟨start,start+width+1,by omega⟩
  let es := stopAt (trigger effects (rhythm.loopEvents cues 0 span.stop)) cut
  let ticks := List.range' start (width+1)
  let loads := ticks.map (fun t => (t,loadAt es id t))
  (List.range 10).all fun limit =>
    let expected := loads.find? fun p => limit < p.2
    let report := loopOverloadReportIn rhythm cues effects id span limit cut
    report.map (fun r => (r.tick,r.load)) == expected

#guard (List.range 8).all fun cut => (List.range 8).all fun start =>
  (List.range 3).all (replayWindow cut start)

#guard (loopContributionsUntil rhythm cues effects id 3 3).map
  (fun r => (r.markerIndex,r.templateIndex,r.load)) == [(0,0,2),(1,0,1),(2,0,1)]
#guard loopContributionsUntil rhythm cues effects id 6 3 == []
#guard (loopOverloadReportIn rhythm cues effects id ⟨4,7,by decide⟩ 1 3).map
  (fun r => (r.tick,r.load)) == some (4,2)
#guard loopOverloadReportIn rhythm cues effects id ⟨4,7,by decide⟩ 2 3 == none
#guard (loopOverloadReportIn rhythm cues effects id ⟨4,7,by decide⟩ 4).map Overload.tick == some 6
#guard CopyLimit.ofLoads 5 0 4 == .infeasible
#guard CopyLimit.ofLoads 5 0 5 == .unlimited
#guard CopyLimit.ofLoads 5 1 5 == .maximum 0
#guard CopyLimit.ofLoads 5 2 10 == .maximum 2

private def far := 10^50
private def ramp (_ : Unit) : List (Emitter Nat) :=
  [{ id := 1, start := 0, burst := 1, lifetime := far, positive := by decide }]
private def every : Window := ⟨0,1,by decide⟩
private def starts : Timeline Nat Unit := [⟨0,()⟩]

#guard firstLoopOverload every starts ramp id 0 == some 0
#guard firstLoopOverload every starts ramp id far == none
#guard firstLoopOverload every starts ramp id (far/2) == some (far/2)
#guard loopOverloadReportUntil every starts ramp id far (far-1) ==
  some ⟨far-1,[⟨0,⟨0,()⟩,0,1,far,1⟩]⟩

#guard (loopOverloadReportIn every starts ramp id ⟨far,far+far,by unfold far; decide⟩
  (far-2) far).map (fun r => (r.tick,r.load)) == some (far,far-1)

private def fixed (i : Nat) := if i == 2 then 4 else 0
private def extra (i : Nat) := if i == 1 then 1 else 0

#guard loopCopyLimit rhythm cues effects fixed extra 3 == .infeasible
#guard loopCopyLimit rhythm cues effects fixed extra 4 == .maximum 0
#guard loopCopyLimit rhythm cues effects fixed extra 10 == .maximum 1
#guard loopCopyLimit rhythm cues effects fixed (fun _ => 0) 4 == .unlimited
#guard loopCopyLimit rhythm cues effects fixed (fun _ => 0) 3 == .infeasible
#guard loopCopyLimit rhythm [] effects id id 0 == .unlimited
#guard loopCopyLimit every starts ramp id id (far * (far+1)) == .maximum far

-- This fixture has no births before tick 1. All intro particles and the first
-- repeating copies expire by tick 7. The remaining load repeats every 3 ticks.
private def compareCopies (base add : Nat → Nat) :=
  let es := trigger effects (rhythm.loopEvents cues 0 16)
  let ticks := List.range 16
  (List.range 21).all fun budget =>
    let result := loopCopyLimit rhythm cues effects base add budget
    (List.range 23).all fun n =>
      result.allows n == ticks.all fun t =>
        decide (loadAt es base t + n * loadAt es add t ≤ budget)

#guard [fixed,extra,id,fun _ => 0].all fun base =>
  [fixed,extra,id,fun _ => 0].all (compareCopies base)

private def intro := loopLayer rhythm cues effects fixed
private def sparks := loopLayer rhythm cues effects extra
private def empty := loopLayer rhythm [] effects id
private def dense := loopLayer every starts ramp id

#guard intro.copyLimit sparks 3 == .infeasible
#guard intro.copyLimit sparks 4 == .maximum 0
#guard intro.copyLimit sparks 12 == .maximum 1
#guard intro.copyLimit empty 4 == .unlimited
#guard intro.copyLimit empty 3 == .infeasible
#guard empty.copyLimit empty 0 == .unlimited
#guard dense.copyLimit dense (far * (far+1)) == .maximum far
#guard sparks.loadAt ⟨2,4⟩ 4 == 0
#guard sparks.loadAt ⟨2,5⟩ 5 == 2
#guard sparks.loadAt ⟨2,1⟩ 7 == 0
#guard dense.loadAt ⟨far,far+1⟩ (far-1) == 0

private def checkAlignment (a b : LoopLayer) :=
  let t := a.alignmentTick b
  let load := a.combined b (a.align t) (List.replicate 3 (b.align t)) t
  load == a.peakLoad + 3*b.peakLoad

#guard [intro,sparks,empty,dense].all fun a => [intro,sparks,empty,dense].all (checkAlignment a)

-- Shift emitter starts into global time before suppressing births.
private def launches : List Launch := (List.range 6).flatMap fun start =>
  (List.range 9).map fun cut => ⟨start,cut⟩
private def explicit (x : Launch) :=
  let es := trigger effects (rhythm.loopEvents cues 0 10)
  stopAt (es.map fun e => e.shift x.start) x.cut

#guard launches.all fun a => launches.all fun b =>
  let es := explicit a
  let more := explicit b
  (List.range 10).all fun t =>
    intro.combined sparks a [b] t == loadAt es fixed t + loadAt more extra t

private def windows : List Window := (List.range 10).flatMap fun a =>
  (List.range 11).filterMap fun b => if h : a < b then some ⟨a,b,h⟩ else none

-- Enumerate global observations in increasing order and starts in decreasing
-- order so that the first maximum implements both tie rules independently.
private def compareWindow (allowed span : Window) :=
  let samples := (List.range' span.start (span.stop-span.start)).flatMap fun t =>
    (List.range' allowed.start (allowed.stop-allowed.start)).reverse.map fun s =>
      let x : Launch := ⟨s,t+1⟩
      LaunchPeak.mk t x (loadAt (explicit x) id t)
  let highest := samples.foldl (fun m r => max m r.load) 0
  let report := launchPeakIn rhythm cues effects id allowed span
  samples.find? (fun r => r.load == highest) == some report

#guard windows.length == 55
#guard windows.all fun allowed => windows.all (compareWindow allowed)

private def later : Window := ⟨4,8,by decide⟩
#guard launchPeakIn rhythm cues effects id later every == ⟨0,⟨7,1⟩,0⟩
#guard launchCopyLimitIn rhythm cues effects id later every 4 4 == .unlimited
#guard launchCopyLimitIn rhythm cues effects id later every 4 3 == .infeasible
#guard launchCopyLimitIn rhythm cues effects id later ⟨5,6,by decide⟩ 1 2 == .maximum 0
#guard launchCopyLimitIn rhythm cues effects id later ⟨5,6,by decide⟩ 1 5 == .maximum 2
#guard launchPeakIn every starts ramp id ⟨0,far,by decide⟩ ⟨far,far+1,by decide⟩ ==
  ⟨far,⟨1,far+1⟩,far⟩

private def risk := firstLaunchOverloadIn rhythm cues effects id later ⟨4,10,by decide⟩

#guard risk 3 2 0 == some ⟨4,⟨7,5⟩,3⟩
#guard risk 3 3 0 == none
#guard risk 3 3 1 == some ⟨5,⟨4,6⟩,5⟩
#guard risk 3 7 2 == some ⟨6,⟨4,7⟩,11⟩
#guard risk 3 19 2 == none
#guard firstLaunchOverloadIn rhythm cues effects id later every 0 0 7 == none
#guard firstLaunchOverloadIn every starts ramp id every ⟨0,far,by decide⟩ 1 (far*far) far ==
  some ⟨far-1,⟨0,far⟩,far*far+1⟩

-- Exhaust both launches separately, including early cuts and surviving particles.
private def totals (allowed : Window) (t : Nat) :=
  let loads := ((List.range' allowed.start (allowed.stop-allowed.start)).flatMap fun s =>
    (List.range 11).map fun cut => loadAt (explicit ⟨s,cut⟩) id t).eraseDups
  (loads.flatMap fun a => loads.map fun b => 3+a+b).foldl max 0

private def compareRisk (allowed : Window) :=
  let samples := (List.range 10).map fun t => (t,totals allowed t)
  [0,3,6,9].all fun start =>
    (List.range 21).all fun budget =>
      let first := samples.find? fun (t,v) => start ≤ t && budget < v
      let report := firstLaunchOverloadIn rhythm cues effects id allowed
        ⟨start%10,10,Nat.mod_lt _ (by decide)⟩ 3 budget 2
      report.map (fun r => (r.tick,r.total)) == first &&
        report.all fun r => allowed.active r.launch.start &&
          r.total == 3 + 2 * loadAt (explicit r.launch) id r.tick

#guard [every,later,rhythm,⟨0,10,by decide⟩].all compareRisk

-- Replay each declaration in isolation, preserving duplicate IDs and timestamps.
private def replayRows (x : Launch) (t copies : Nat) :=
  cues.zipIdx.flatMap fun (m,i) =>
    (effects m.event).zipIdx.filterMap fun (e,j) =>
      let events := rhythm.loopEvents [m] 0 (t+1)
      let shifted := (trigger (fun _ => [e]) events).map fun a => a.shift x.start
      let count := copies * loadAt (stopAt shifted x.cut) (fun _ => 1) t
      let row : Contribution Bool Nat := ⟨i,m,j,e.id,count,e.id⟩
      if 0 < row.load then some row else none

#guard launches.all fun x => (List.range 12).all fun t =>
  [0,1,3].all fun n => launchContributions rhythm cues effects id x t n == replayRows x t n

#guard launchContributions every starts ramp id ⟨0,far⟩ far far ==
  [⟨0,⟨0,()⟩,0,1,far*(far-1),1⟩]
#guard launchContributions every starts ramp id ⟨far,far+1⟩ (far-1) 1 == []
#guard Launch.live every ⟨far,far+1⟩ (far-1) 0 (ramp ())[0] == 0
#guard (risk 3 7 2).map (fun r =>
  (launchContributions rhythm cues effects id r.launch r.tick 2).map fun row =>
    (row.markerIndex,row.templateIndex,row.count,row.load)) ==
  some [(0,0,2,4),(1,0,2,2),(2,0,2,2)]

#guard Overload.load (E := Unit) (I := Unit)
  ⟨0,List.replicate 100000 ⟨0,⟨0,()⟩,0,(),2,3⟩⟩ == 600000

end GamelibTest.ParticleReport
