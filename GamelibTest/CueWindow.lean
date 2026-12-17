import Gamelib.Verification.CueWindow

namespace GamelibTest.CueWindow
open Gamelib

private abbrev Tick := CueTick Nat Unit Unit String
private def program : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

private def press : Tick := ⟨[(0,())],[]⟩
private def sound : Tick := ⟨[],[⟨0,(),"click"⟩]⟩
private def both : Tick := ⟨press.triggers,sound.outputs⟩
private def quiet : Tick := ⟨[],[]⟩
private def waiting := press.retain [] program
private def played := both.retain [] program

#guard press.check [] program == none
#guard press.check [] program true == some (.response 0 [.unfinished 0 1])
#guard waiting == [⟨0,(),0,[]⟩]
#guard played == [⟨0,(),0,[(0,(),"click")]⟩]
#guard sound.check waiting program == none
#guard sound.check played program == some (.response 0 [.count 0 2])
#guard quiet.check waiting program == some (.response 0 [.count 0 0])
#guard quiet.check played program true == none
#guard sound.check [] program == some (.orphan 0 0)
#guard sound.retain waiting program == []
#guard press.check waiting program == some (.duplicate 0)
#guard press.check (sound.retain waiting program) program == none
#guard ({sound with outputs := sound.outputs ++ [Cue.mk 3 () "click"]}).check waiting program ==
  some (.orphan 1 3)

private def pair : Tick := ⟨[(0,()),(1,())],[]⟩
private def mixed : Tick :=
  ⟨[(0,()),(2,()),(2,()),(0,())],[⟨9,(),"click"⟩,⟨2,(),"click"⟩,⟨8,(),"click"⟩]⟩
private def problems : List (CueTickIssue Nat String) :=
  [.duplicate 0,.duplicate 0,.duplicate 2,.orphan 0 9,.orphan 2 8,.response 1 [.count 0 0]]

#guard mixed.issues (pair.retain [] program) program == problems
#guard program.firstIssues [] [pair,mixed,sound] true 6 == problems.map (.tick 7)
#guard program.firstIssues [] [pair,quiet] ==
  [.tick 1 (.response 0 [.count 0 0]),.tick 1 (.response 1 [.count 0 0])]
#guard program.firstIssues [] [pair] == []
#guard program.firstIssues [] [pair] true == [.unfinished 0,.unfinished 1]
#guard program.firstIssues (pair.retain [] program) [] true == [.unfinished 0,.unfinished 1]
#guard program.firstIssues [] [press,sound] true == []
#guard pair.issues [] program true ==
  [.response 0 [.unfinished 0 1],.response 1 [.unfinished 0 1]]

-- Compare every split of a three-tick recording with its unsplit diagnostics.
private def splitReports (ticks : List Tick) (cut : Nat) (closed : Bool) :=
  let prior := ticks.take cut
  match program.runTicks [] prior false 6 with
  | .error _ => program.firstIssues [] prior false 6
  | .ok next => program.firstIssues next (ticks.drop cut) closed (6 + prior.length)

#guard Id.run do
  let options := [press,sound,both,quiet,pair,mixed]
  for a in options do
    for b in options do
      for c in options do
        let ticks := [a,b,c]
        for closed in [false,true] do
          let expected := program.firstIssues [] ticks closed 6
          for cut in [:4] do
            if splitReports ticks cut closed != expected then return false
  return true

private def loopGame : System Bool Bool Unit := ⟨false,fun s _ => some ⟨!s,[]⟩⟩
private def read (pending play : Bool) (_ : Change Bool Unit) :=
  if pending then (if play then sound else quiet) else press
private def openLoop (_ : Bool) := false

#guard program.findTickIssue loopGame read openLoop [true] 2 == .unreachable
#guard program.findTickIssue loopGame read openLoop [true,false] 1 == .cutoff
#guard program.findTickIssue loopGame read openLoop [true,false] 2 == .found [true,false]
#guard program.diagnoseTicks loopGame read openLoop [true,true,true,false] ==
  some (.response 0 [.count 0 0])
#guard program.diagnoseTicks loopGame read openLoop (List.replicate 10000 true) == none

-- Compare the two-tick window with the complete plan for all counts through two.
private def full := program.plan [⟨0,(0,())⟩]
#guard Id.run do
  for start in [:3] do
    for finish in [:3] do
      let first : Tick := ⟨press.triggers,List.replicate start ⟨0,(),"click"⟩⟩
      let last : Tick := ⟨[],List.replicate finish ⟨0,(),"click"⟩⟩
      let ok := (first.check [] program).isNone &&
        (last.check (first.retain [] program) program true).isNone
      let trace := first.outputs.map (Timed.mk 0) ++ last.outputs.map (Timed.mk 1)
      if ok != full.accepts 1 trace then return false
  return true

-- Compare overlapping relative windows with the absolute-time recording.
private def sequencePlan := program.plan ((List.range 3).map fun n => ⟨n,(n,())⟩)

#guard Id.run do
  for mask in [:4096] do
    let mut pending := []
    let mut valid := true
    let mut trace := []
    for time in [:4] do
      let outputs := ((List.range 3).filter (fun i => mask.testBit (time*3+i))).map
        (fun id => Cue.mk id () "click")
      let tick : Tick := ⟨if time < 3 then [(time,())] else [],outputs⟩
      if (tick.check pending program (time == 3)).isSome then valid := false
      pending := tick.retain pending program
      trace := trace ++ outputs.map (Timed.mk time)
    if !pending.isEmpty || valid != sequencePlan.accepts 3 trace then return false
  return true

private def staggered : CueProgram Unit Unit String :=
  {program with responses := fun _ =>
    [⟨(),["click"],⟨0,0,by decide⟩,⟨1,1,by decide⟩⟩,
     ⟨(),["click"],⟨1,2,by decide⟩,⟨1,1,by decide⟩⟩]}

#guard press.check [] staggered == some (.response 0 [.count 0 0])
#guard both.check [] staggered == none
#guard quiet.check (both.retain [] staggered) staggered true == some (.response 0 [.unfinished 1 2])
#guard sound.check (quiet.retain (both.retain [] staggered) staggered) staggered true == none

private def batch (ticks : List Tick) (closed := false) :=
  program.runTicks [] ticks closed

#guard (batch [press,sound] true).toOption == some []
#guard (program.runTicks waiting []).toOption == some waiting
#guard (program.runTicks waiting [sound]).toOption == some []
#guard match program.runTicks waiting [] true with
  | .error (.unfinished 0) => true
  | _ => false
#guard match batch [press,quiet,sound] with
  | .error (.tick 1 (.response 0 [.count 0 0])) => true
  | _ => false
#guard match program.runTicks waiting [quiet] false 7 with
  | .error (.tick 7 (.response 0 [.count 0 0])) => true
  | _ => false
#guard match batch [press,sound,press,sound,sound] with
  | .error (.tick 4 (.orphan 0 0)) => true
  | _ => false
#guard (batch [press,sound,press,sound] true).toOption == some []
#guard (batch [] true).toOption == some []

private def game : System Bool Nat Unit where
  initial := false
  step s a := if a > 3 then none else some ⟨if a == 0 then s else !s,[]⟩
private def frames (s : Bool) (a : Nat) (_ : Change Bool Unit) : List Tick :=
  if a == 0 then []
  else if !s then [press]
  else if a == 1 then [sound]
  else if a == 2 then [sound,press,quiet] else [quiet,sound]
private def watched := program.watchBatches game frames openLoop

example {s : Bool} {ws : List (CueWindow Nat Unit Unit String)}
    (seen : watched.Reachable (s,some ws)) : ws.length ≤ 1 := by
  apply program.watchBatches_bound game frames openLoop 1 1 _ _ seen
  · intro state a out _ tick m
    unfold frames at m
    repeat
      first | split at m | simp [press,sound,quiet] at m <;> grind
  · simp [program]

#guard ReplayAudit.firstSignal.findIssue watched [0,1] 3 == .unreachable
#guard ReplayAudit.firstSignal.findIssue watched [1,2] 2 == .found [1,2]
#guard ReplayAudit.firstSignal.diagnose watched [1,0,0,1] == none
#guard ReplayAudit.firstSignal.diagnose watched [1,0,2] ==
  some (.tick 2 (.response 0 [.count 0 0]))
#guard ReplayAudit.firstSignal.diagnose watched [1,3] ==
  some (.tick 0 (.response 0 [.count 0 0]))
#guard match ReplayAudit.firstSignal.inspect watched [1,0,2] with
  | .failed 2 (true,some prev) 2 (false,none) [issue] (.tick 2 (.response 0 [.count 0 0])) =>
    prev == waiting && issue == .tick 2 (.response 0 [.count 0 0])
  | _ => false
#guard match ReplayAudit.firstSignal.inspect watched [1,4] with
  | .rejected 1 (true,some prev) 4 => prev == waiting
  | _ => false

-- Compare batches at every split point with explicit single-tick checks.
private def reference (ticks : List Tick) (closed : Bool) :
    Except (CueBatchIssue Nat String) (List (CueWindow Nat Unit Unit String)) := Id.run do
  let mut state := []
  for (tick,i) in ticks.zipIdx do
    if let some issue := tick.check state program then return .error (.tick i issue)
    state := tick.retain state program
  if closed then
    if let some w := state.head? then return .error (.unfinished w.id)
  return .ok state

#guard Id.run do
  for code in [:256] do
    let ticks := (List.range 4).map fun i =>
      match code / 4^i % 4 with
      | 0 => quiet
      | 1 => press
      | 2 => sound
      | _ => both
    for closed in [true,false] do
      let expected := reference ticks closed
      for cut in [:5] do
        let result : Except (CueBatchIssue Nat String) (List (CueWindow Nat Unit Unit String)) := match batch (ticks.take cut) with
          | .error issue => .error issue
          | .ok state => program.runTicks state (ticks.drop cut) closed cut
        match expected,result with
        | .ok a,.ok b => if a != b then return false
        | .error x,.error y => if x != y then return false
        | _,_ => return false
  return true

private def race : System Bool Nat Unit where
  initial := false
  step s a :=
    if a == 0 then some ⟨s,[]⟩
    else if s then if a == 3 then some ⟨false,[]⟩ else none
    else if a == 1 || a == 2 then some ⟨true,[]⟩ else none

private def raceFrames (_ : Bool) (a : Nat) (_ : Change Bool Unit) : List Tick :=
  match a with
  | 1 => [quiet,quiet,quiet,press,quiet]
  | 2 => [press]
  | 3 => [quiet,sound,quiet,quiet,quiet,quiet]
  | _ => []

private def raceWatch := program.watchBatches race raceFrames openLoop
private def raceActions := [0,1,2,3]
private def missing : CueTickIssue Nat String := .response 0 [.count 0 0]

#guard ReplayAudit.firstSignal.findIssue raceWatch raceActions 2 == .found [1]
#guard program.earliestIssue race raceFrames openLoop raceActions 10 == .found 2 [2,3]
#guard program.earliestIssue race raceFrames openLoop [0,2] 10 == .unreachable
#guard program.earliestIssue race raceFrames openLoop raceActions 0 == .cutoff 0
#guard program.failureTime race raceFrames openLoop [1] == some (5,.tick 4 missing)
#guard program.failureTime race raceFrames openLoop [2,0,0,3] == some (2,.tick 0 missing)
#guard program.failureTime race raceFrames openLoop [2,3,0] == none
#guard program.failureTime race raceFrames openLoop [2,2] == none
#guard program.failureTime race raceFrames openLoop [2] == none
#guard program.failureTime race raceFrames id [2] == some (1,.unfinished 0)

#guard program.findStall race raceFrames openLoop [0] 10 == .unreachable
#guard program.findStall race raceFrames openLoop [2,3] 10 == .unreachable
#guard program.findStall race raceFrames openLoop [0,2,3] 1 == .cutoff
#guard program.findStall race raceFrames openLoop [0,2,3] 2 == .found [2] [0]
#guard program.findStall race raceFrames id [0,2,3] 10 == .unreachable

#guard program.longestStall race raceFrames openLoop [0,2,3] 1 == .unbounded [2] [0]
#guard program.longestStall race raceFrames openLoop [0,2] 1 == .unbounded [2] [0]
#guard program.longestStall race raceFrames openLoop [0] 0 == .longest [] []
#guard program.longestStall race raceFrames openLoop [0,2] 0 == .cutoff
#guard program.longestStall race raceFrames id [0,2] 1 == .longest [] []

#guard program.findStallOver race raceFrames openLoop [0,2] 3 4 == .cutoff
#guard program.findStallOver race raceFrames openLoop [0,2] 3 5 == .found [2,0,0,0,0]
#guard program.findStallOver race raceFrames openLoop [0] 0 5 == .unreachable
#guard program.findStallOver race raceFrames id [0,2] 0 5 == .unreachable
#guard program.findStallOver race raceFrames openLoop [0,2] 0 2 == .found [2,0]

private def bounded := program.earliestIssueWithin race raceFrames openLoop raceActions
#guard bounded 0 10 == .unreachable
#guard bounded 1 10 == .found 5 [1]
#guard bounded 2 10 == .found 2 [2,3]
#guard bounded 2 0 == .cutoff 0
#guard program.earliestIssueWithin race raceFrames openLoop [0,2,3] 1 10 == .unreachable

private def endPaused (s : Bool) (a : Nat) (out : Change Bool Unit) :=
  if s then [] else raceFrames s a out
#guard program.longestStall race endPaused openLoop [2,3] 4 == .longest [2] [3]
#guard program.failureTime race endPaused (!·) [2,3] == some (1,.unfinished 0)

#guard program.earliestIssueWithin race endPaused (!·) [2,3] 1 10 == .unreachable
#guard program.earliestIssueWithin race endPaused (!·) [2,3] 2 10 == .found 1 [2,3]

#guard program.issueTradeoffs race raceFrames openLoop raceActions 0 == .cutoff
#guard program.issueTradeoffs race raceFrames openLoop [0,2] 10 == .complete []
#guard program.issueTradeoffs race endPaused (!·) [2,3] 10 == .complete [⟨1,2,[2,3]⟩]

private def unfinished : CueBatchIssue Nat String → Bool
  | .unfinished _ => true
  | _ => false

#guard program.earliestIssue race raceFrames id raceActions 10 unfinished == .found 1 [2]
#guard program.earliestIssue race raceFrames id raceActions 10 (fun e => !unfinished e) ==
  .found 5 [1]
#guard program.earliestIssueWithin race raceFrames id [2,3] 2 10 (fun e => !unfinished e) ==
  .unreachable
#guard program.issueTradeoffs race raceFrames id raceActions 10 (fun e => !unfinished e) ==
  .complete [⟨5,1,[1]⟩]

-- Both inputs fail at the same cost. The first tick of input 1 already
-- fails, so its second tick cannot supply a matching first diagnostic.
private def tied (_ : Bool) (a : Nat) (_ : Change Bool Unit) : List Tick :=
  if a == 1 then [sound,⟨[(1,()),(1,())],[]⟩] else [⟨[(1,()),(1,())],[]⟩]

private def duplicateOne : CueBatchIssue Nat String → Bool
  | .tick _ (.duplicate 1) => true
  | _ => false

#guard program.earliestIssue race tied openLoop [1] 10 duplicateOne == .unreachable
#guard program.earliestIssue race tied openLoop [1,2] 10 duplicateOne == .found 1 [2]
#guard program.earliestIssueWithin race tied openLoop [1,2] 1 10 duplicateOne == .found 1 [2]
#guard program.issueTradeoffs race tied openLoop [1,2] 10 duplicateOne == .complete [⟨1,1,[2]⟩]
#guard program.issueTradeoffs race tied openLoop [1,2] 10 (fun _ => false) == .complete []

private def paired (_ : Bool) (a : Nat) (_ : Change Bool Unit) :=
  if a == 2 then [pair] else [quiet,sound]

private def second : CueBatchIssue Nat String → Bool
  | .tick _ (.response 1 _) | .unfinished 1 => true
  | _ => false

#guard program.earliestIssue race paired openLoop [2,3] 10 second == .unreachable
#guard program.earliestIssue race paired openLoop [2,3] 10 second true == .found 2 [2,3]
#guard program.earliestIssueWithin race paired openLoop [2,3] 1 10 second true == .unreachable
#guard program.earliestIssueWithin race paired openLoop [2,3] 2 10 second true == .found 2 [2,3]
#guard program.issueTradeoffs race paired openLoop [2,3] 10 second true ==
  .complete [⟨2,2,[2,3]⟩]
#guard program.failureTime race paired openLoop [2,3] second true ==
  some (2,.tick 0 (.response 1 [.count 0 0]))
#guard program.failureTime race paired openLoop [2,3] second == none
#guard program.failureTime race paired openLoop [2,3,2] second true == none
#guard program.failureTime race paired id [2] second true == some (1,.unfinished 1)
#guard program.earliestIssue race paired id [2,3] 10 second true == .found 1 [2]
#guard program.earliestIssue race tied openLoop [1] 10 duplicateOne true == .unreachable

#guard program.firstFailureTime race raceFrames openLoop [] == none
#guard program.firstFailureTime race raceFrames openLoop [2,2,3] == none
#guard program.firstFailureTime race raceFrames openLoop [2,0,3,3] == some ⟨3,2,.tick 0 missing⟩
#guard program.firstFailureTime race raceFrames openLoop [1,2] == some ⟨1,5,.tick 4 missing⟩
#guard program.firstFailureTime race endPaused (!·) [2,3,0] == some ⟨2,1,.unfinished 0⟩
#guard program.firstFailureTime race paired openLoop [2,3,2] second == none
#guard program.firstFailureTime race paired openLoop [2,3,2] second true ==
  some ⟨2,2,.tick 0 (.response 1 [.count 0 0])⟩
#guard program.firstFailureTime race raceFrames openLoop
  (2 :: List.replicate 10000 0 ++ [3,0]) == some ⟨10002,2,.tick 0 missing⟩

-- Check the one-pass result against every prefix of every four-input recording.
#guard Id.run do
  for code in [:256] do
    let path := (List.range 4).map fun i => code / 4^i % 4
    for closed in [openLoop,id] do
      for simultaneous in [false,true] do
        let expected := (List.range 5).findSome? fun n =>
          (program.failureTime race paired closed (path.take n) second simultaneous).map
            fun (elapsed,issue) => TimedCueIssue.mk n elapsed issue
        if program.firstFailureTime race paired closed path second simultaneous != expected then
          return false
  return true

-- Compare the single pass with the full report, including closing boundaries.
#guard Id.run do
  for code in [:64] do
    let ticks := (List.range 3).map fun i =>
      match code / 4^i % 4 with
      | 0 => quiet
      | 1 => pair
      | 2 => sound
      | _ => mixed
    for finish in [false,true] do
      let issues := program.firstIssues [] ticks finish
      for simultaneous in [false,true] do
        let candidates := if simultaneous then issues else issues.take 1
        let expected := (candidates.find? second).map fun e => (e.elapsed ticks.length,e)
        let actual := program.failureTime race (fun _ _ _ => ticks) (fun _ => finish)
          [1] second simultaneous
        if actual != expected then return false
  return true

#guard program.failureTime race (fun _ _ _ => List.replicate 10000 quiet ++ [pair,quiet])
  openLoop [1] second true == some (10002,.tick 10001 (.response 1 [.count 0 0]))

-- Compare both failing routes while varying the ticks after the first missed cue.
#guard Id.run do
  for longDelay in [:5] do
    for shortDelay in [:5] do
      for extra in [:5] do
        let read := fun (_ : Bool) (a : Nat) (_ : Change Bool Unit) =>
          match a with
          | 1 => List.replicate longDelay quiet ++ [press,quiet]
          | 2 => List.replicate shortDelay quiet ++ [press]
          | 3 => quiet :: List.replicate extra sound
          | _ => []
        let .complete plans := program.issueTradeoffs race read openLoop raceActions 10
          | return false
        let direct : Tradeoff Nat := ⟨longDelay + 2,1,[1]⟩
        let split : Tradeoff Nat := ⟨shortDelay + 2,2,[2,3]⟩
        let faster := shortDelay < longDelay
        if plans.length != (if faster then 2 else 1) then return false
        if (Tradeoff.bestWithin plans 0).isSome then return false
        if Tradeoff.bestWithin plans 1 != some direct then return false
        if Tradeoff.bestWithin plans 2 != some (if faster then split else direct) then return false
        if program.earliestIssueWithin race read openLoop raceActions 1 10 !=
            .found (longDelay + 2) [1] then return false
        match program.earliestIssueWithin race read openLoop raceActions 2 10 with
        | .found elapsed path =>
          if elapsed != min longDelay shortDelay + 2 || path.length > 2 then return false
          if (program.failureTime race read openLoop path).map Prod.fst != some elapsed then
            return false
        | _ => return false
        match program.earliestIssue race read openLoop raceActions 10 with
        | .found elapsed path =>
          if elapsed != min longDelay shortDelay + 2 then return false
          if path != [1] && path != [2,3] then return false
          if (program.failureTime race read openLoop path).map Prod.fst != some elapsed then
            return false
        | _ => return false
  return true

end GamelibTest.CueWindow
