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

private def endPaused (s : Bool) (a : Nat) (out : Change Bool Unit) :=
  if s then [] else raceFrames s a out
#guard program.failureTime race endPaused (!·) [2,3] == some (1,.unfinished 0)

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
        match program.earliestIssue race read openLoop raceActions 10 with
        | .found elapsed path =>
          if elapsed != min longDelay shortDelay + 2 then return false
          if path != [1] && path != [2,3] then return false
          if (program.failureTime race read openLoop path).map Prod.fst != some elapsed then
            return false
        | _ => return false
  return true

end GamelibTest.CueWindow
