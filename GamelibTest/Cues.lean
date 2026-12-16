import Gamelib.Verification.Cues

namespace GamelibTest.Cues
open Gamelib

private abbrev Event := Timed Nat (Cue Nat String String)
private abbrev Recording := CueRecording Nat String String
private def response (channel asset : String) (delay : Nat) : CueRule Nat String String :=
  ⟨⟨1,7⟩,channel,[asset],⟨0,delay,by omega⟩,⟨1,1,by decide⟩⟩

private def plan : CuePlan Nat String String :=
  ⟨⟨[("icon",["ui"]),("bell",["audio"]),("stars",["fx"])]⟩,
    [response "ui" "icon" 0,response "audio" "bell" 2,response "fx" "stars" 1]⟩
private def icon : Event := ⟨1,7,"ui","icon"⟩
private def sound : Event := ⟨3,7,"audio","bell"⟩
private def spark : Event := ⟨2,7,"fx","stars"⟩
private def early : Event := ⟨1,7,"audio","bell"⟩
private def start : Recording := ⟨0,[],false⟩
private def finish : Recording := ⟨3,[icon,spark,sound],true⟩

#guard plan.liveIssues 0 [] == []
#guard plan.liveIssues 1 [] == [.count 0 0]
#guard plan.liveIssues 1 [icon] == []
#guard plan.liveIssues 1 [icon,early,early] == [.count 1 2]
#guard plan.liveIssues 2 [icon,spark] == []
#guard plan.liveIssues 3 [icon,spark] == [.count 1 0]
#guard plan.liveIssues 1 [icon,sound] == [.future 1]
#guard plan.liveIssues 1 [icon,⟨1,7,"fx","bell"⟩] == [.binding 1 .wrongChannel,.unexpected 1]
#guard plan.liveIssues 3 finish.trace == []
#guard plan.inspectChange start ⟨1,[icon],true⟩ [icon] ==
  some (.cues [.unfinished 1 3,.unfinished 2 2])
#guard plan.inspectChange finish start [] == some (.clock 3 0)
#guard plan.inspectChange finish {finish with closed := false} [] == some .changedAfterClose
#guard plan.inspectChange finish finish [] == none
#guard plan.inspectChange ⟨1,[icon],false⟩ finish [early,spark,sound] == some (.backdated 1)
#guard plan.inspectChange start finish [icon,sound,spark] == some .traceMismatch
#guard plan.inspectChange start finish [icon,spark,sound] == none

private def read : Nat → Recording
  | 0 => start
  | 1 => ⟨1,[icon],false⟩
  | 2 => ⟨2,[icon,spark],false⟩
  | 3 => finish
  | _ => ⟨3,[icon,spark],true⟩
private def game : System Nat Bool Event where
  initial := 0
  step s play :=
    match s with
    | 0 => some ⟨1,[icon]⟩
    | 1 => some ⟨2,[spark]⟩
    | 2 => if play then some ⟨3,[sound]⟩ else some ⟨4,[]⟩
    | _ => none

private def audit : ReplayAudit Nat Bool Event (RecordingIssue String) :=
  plan.replayAudit read (fun e => [e])
#guard audit.findIssue game [true] 4 == .unreachable
#guard audit.findIssue game [true,false] 2 == .cutoff
#guard audit.findIssue game [true,false] 3 == .found [true,true,false]
#guard audit.inspect game [true,true,false] == .failed 2 2 false 4 [] (.cues [.count 1 0])
#guard audit.inspect game [true,true,true] == .passed 3

#guard ({plan with rules := [{response "audio" "bell" 2 with variants := []}]}).liveIssues 0 [] ==
  [.noVariants 0]
#guard ({plan with rules := [response "audio" "icon" 2]}).liveIssues 0 [] ==
  [.variant 0 "icon" .wrongChannel]
#guard ({plan with rules := [{response "audio" "bell" 2 with count := ⟨0,0,by decide⟩}]}).liveIssues
  1 [early] == [.count 0 1]

-- Cover every subset of four possible bell ticks and every count interval up to three.
#guard Id.run do
  for lo in [:4] do
    for extra in [:(4-lo)] do
      for duration in [:4] do
        let rule := {response "audio" "bell" duration with count := ⟨lo,lo+extra,by omega⟩}
        let single := {plan with rules := [rule]}
        for mask in [:16] do
          let ticks := ((List.range 4).filter mask.testBit).map (· + 1)
          let trace := ticks.map fun tick => {sound with atTime := tick}
          for now in [:6] do
            let seen := ticks.all (fun t => t <= now && t <= duration+1)
            let expected := seen && ticks.length <= lo+extra &&
              (now < duration+1 || lo <= ticks.length)
            if (single.liveIssues now trace).isEmpty != expected then return false
            if now >= duration+1 && single.liveIssues now trace != single.issues now trace then
              return false
  return true

private abbrev Trigger := Timed Nat (Nat × Bool)
private abbrev Session := CueSession Nat Bool String String
private abbrev Signal := Trigger ⊕ Event
private def program : CueProgram Bool String String where
  catalog := plan.catalog
  responses loud :=
    if loud then [⟨"audio",["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩] else []

private def press (tick id : Nat) : Trigger := ⟨tick,id,true⟩
private def ring (tick id : Nat) : Event := ⟨tick,id,"audio","bell"⟩
private def empty : Session := ⟨[],start⟩
private def first : Session := ⟨[press 1 0],⟨1,[],false⟩⟩
private def two := [press 1 0,press 2 1]
private def complete : Session := ⟨two,⟨4,[ring 2 0,ring 2 1],true⟩⟩

#guard program.issues complete == none
#guard program.issues ⟨two,⟨4,[ring 2 0],true⟩⟩ == some (.feedback (.cues [.count 1 0]))
#guard program.issues ⟨two,⟨4,[ring 2 0,ring 2 0],true⟩⟩ ==
  some (.feedback (.cues [.count 0 2,.count 1 0]))
#guard program.issues ⟨[press 1 0,press 2 0],⟨3,[ring 2 0],false⟩⟩ == some (.duplicate 0)
#guard program.issues ⟨[press 1 0],start⟩ == some (.future 0)
#guard program.issues ⟨[⟨1,0,false⟩],⟨1,[],true⟩⟩ == none
#guard program.inspectChange empty first [] [] == some .triggerMismatch
#guard program.inspectChange first complete [press 2 1] complete.recording.trace == none
#guard program.inspectChange first ⟨[press 1 0,press 1 1],⟨2,[],false⟩⟩ [press 1 1] [] ==
  some (.backdated 1)

private def session : Nat → Session
  | 0 => empty
  | 1 => first
  | 2 => complete
  | _ => ⟨two,⟨4,[ring 2 0],true⟩⟩

private def taps : System Nat Bool Signal where
  initial := 0
  step s play := match s with
    | 0 => some ⟨1,[.inl (press 1 0)]⟩
    | 1 => some ⟨if play then 2 else 3,
        [.inl (press 2 1),.inr (ring 2 0)] ++ if play then [.inr (ring 2 1)] else []⟩
    | _ => none

private def dynamic : ReplayAudit Nat Bool Signal (CueSessionIssue Nat String) :=
  program.replayAudit session (fun e => e.getLeft?.toList) (fun e => e.getRight?.toList)

#guard dynamic.findIssue taps [true] 3 == .unreachable
#guard dynamic.findIssue taps [true,false] 2 == .found [true,false]
#guard dynamic.diagnose taps [true,false] == some (.feedback (.cues [.count 1 0]))

-- Four simultaneous triggers independently require zero or one sound.
-- Each ID receives zero, one or two outputs in the shared window.
#guard Id.run do
  let ids := List.range 4
  for mask in [:16] do
    let triggers := ids.map fun id => (⟨1,id,mask.testBit id⟩ : Trigger)
    for code in [:81] do
      let counts := fun (i : Nat) => code / 3^i % 3
      let trace := ids.flatMap fun id => List.replicate (counts id) (ring 2 id)
      let expected := ids.all fun id => counts id == (mask.testBit id).toNat
      let recorded : Session := ⟨triggers,⟨3,trace,true⟩⟩
      if (program.issues recorded).isNone != expected then return false
      if (program.inspectChange empty recorded triggers trace).isNone != expected then return false
  return true

private def raw : Timeline Nat (Option Bool) :=
  [⟨2,some true⟩,⟨2,none⟩,⟨2,some false⟩,⟨2,some true⟩]

private def fromRaw := program.planSignals id raw 20

#guard CueProgram.occurrences id raw 20 == [press 2 20,⟨2,22,false⟩,press 2 23]
#guard (List.range 5).all fun i =>
  CueProgram.occurrences id (raw.take i) 20 ++ CueProgram.occurrences id (raw.drop i) (20+i)
    == CueProgram.occurrences id raw 20

#guard let trace := [ring 2 23,ring 4 23,ring 3 21]
  fromRaw.locate trace (fromRaw.issues 4 trace) ==
    [(.count 0 0,some 20),(.count 1 2,some 23),(.unexpected 2,some 21)]

#guard (fromRaw.locate [ring 3 99]
    [.variant 1 "icon" .wrongChannel,.noVariants 0,.unfinished 0 4,.future 0,
      .binding 0 .missing,.count 2 0,.unexpected 1]).map Prod.snd ==
    [some 23,some 20,some 20,some 99,some 99,none,none]

#guard let signals := List.replicate 50000 (Timed.mk 1 true)
  let generated := program.planSignals some signals
  let issues := (List.range 50000).reverse.map fun i => CueIssue.count i 0
  generated.locate [] issues ==
    (List.range 50000).reverse.map fun i => (.count i 0,some i)

end GamelibTest.Cues
