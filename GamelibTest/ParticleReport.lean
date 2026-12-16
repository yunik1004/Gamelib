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

end GamelibTest.ParticleReport
