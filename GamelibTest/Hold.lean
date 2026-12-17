import Gamelib.Simulation.Dynamics.Pipe
import Gamelib.Interaction.Hold.Recording
import Gamelib.Interaction.HoldTuning.Indexed

namespace HoldTest
open Gamelib

private def settings (k : Nat) : Hold :=
  if k == 0 then {delay := 3, period := some ⟨2,by decide⟩} else {delay := 2}

#guard Hold.observed settings 0 (10^12) 2 == some 0
#guard Hold.observed settings 0 (10^12) 3 == some 1
#guard Hold.observed settings 0 (10^12) (3 + 2 * 10^12) == some (10^12 + 1)
#guard Hold.observed settings 1 0 (10^12) == some 1

private def read (xs : Timeline Nat (Hold.Input Nat)) :=
  ((Hold.system settings).replay xs).map fun out =>
    (out.state.held,out.signals.map fun e => (e.atTime,e.event))

private def down (t k : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.key ⟨k,true⟩⟩
private def up (t k : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.key ⟨k,false⟩⟩

#guard Hold.tap 0 4 == [down 4 0,up 4 0]
#guard read (Hold.press 0 4 3) == none
#guard read (Hold.compact [down 0 0,⟨1,.tick⟩,⟨3,.tick⟩,⟨4,.cancel⟩]) ==
  some ([],[(3,0,.hold)])
#guard read (Hold.compact [down 0 0,⟨4,.cancel⟩]) == some ([],[])
#guard read (Hold.compact [down 0 0,⟨3,.tick⟩,⟨2,.tick⟩,up 4 0]) == none
#guard ((Hold.system settings).runFrom ⟨5,[]⟩ (Hold.compactFrom 5 (Hold.tap 0 4))).isNone
#guard ((Hold.system settings).runFrom ⟨5,[]⟩ (Hold.compactFrom 5 (Hold.tap 0 5))).isSome

#guard read [down 4 0,up 4 0] == some ([],[(4,0,.tap)])
#guard read [down 4 0,up 6 0] == some ([],[(6,0,.tap)])
#guard read [down 4 0,up 7 0] == some ([],[(7,0,.hold)])
#guard read [down 4 0,down 6 0,⟨7,.tick⟩,⟨7,.tick⟩,up 11 0,up 11 0] ==
  some ([],[(7,0,.hold),(9,0,.again),(11,0,.again)])
#guard read [down 0 0,down 1 1,down 1 2,up 8 0] ==
  some ([(1,1),(2,1)],[(3,0,.hold),(3,1,.hold),(3,2,.hold),(5,0,.again),(7,0,.again)])
#guard read [down 0 0,down 2 1,up 3 1] == some ([(0,0)],[(3,0,.hold),(3,1,.tap)])
#guard read [down 0 0,down 2 2,⟨9,.cancel⟩,up 10 0,down 10 0,up 11 0] ==
  some ([],[(11,0,.tap)])
#guard read [down 2 0,⟨1,.cancel⟩] == none
#guard read [down 2 0,up 1 0] == none
#guard read [down 2 0,⟨1,.tick⟩] == none
#guard read [down 0 1,⟨1000000,.tick⟩] == some ([(1,0)],[(2,1,.hold)])
#guard ((settings 0).between 0 1000000000 1000000004).map Timed.atTime ==
  [1000000001,1000000003]

private def isolated (k : Nat) (xs : Timeline Nat (Hold.Input Nat)) :=
  read (xs.map (Hold.isolateInput k))

#guard isolated 0 [down 0 0,down 1 1,down 1 2,up 8 0] ==
  some ([],[(3,0,.hold),(5,0,.again),(7,0,.again)])
#guard isolated 1 [down 0 0,down 1 1,down 1 2,up 8 0] ==
  some ([(1,1)],[(3,1,.hold)])
#guard isolated 0 [down 0 0,down 3 1,⟨6,.cancel⟩] == some ([],[(3,0,.hold)])
#guard isolated 0 [down 3 1,up 2 1] == none

-- Check two keys and one absent key from every four-event recording.
private def checkIsolation (code : Nat) :=
  let events := fun t => [down t 0,up t 0,down t 1,up t 1,⟨t,.tick⟩,⟨t,.cancel⟩]
  let raw := [0,1,3,7].zipIdx.map fun (t,i) => (events t).getD (code / 6^i % 6) ⟨t,.tick⟩
  [0,1,2].all fun k =>
    let expected := (read raw).map fun (held,signals) =>
      (held.filter (fun p => p.1 == k),signals.filter (fun e => e.2.1 == k))
    isolated k raw == expected

example : (List.range (6^4)).all checkIsolation = true := by native_decide

private def compare (delay period start duration : Nat) :=
  let config := fun (_ : Nat) => Hold.mk (delay+1) (some ⟨period+1,by omega⟩) (by omega)
  let ticks : Timeline Nat (Hold.Input Nat) :=
    (List.range duration).map fun i => ⟨start+i,.tick⟩
  let actual := fun middle =>
    ((Hold.system config).replay (down start 0 :: middle ++ [up (start+duration) 0])).map
      fun out => out.signals.map fun e => (e.atTime,e.event.2)
  let expected := if duration ≤ delay then [(start+duration,Hold.Gesture.tap)]
    else (List.range (duration+1)).filterMap fun i =>
      if i == delay+1 then some (start+i,Hold.Gesture.hold)
      else if delay+1 < i && (i-delay-1) % (period+1) == 0 then some (start+i,.again)
      else none
  actual [] == some expected && actual ticks == some expected

example : ((List.range 5).all fun d => (List.range 5).all fun p =>
    (List.range 4).all fun s => (List.range 24).all (compare d p s)) = true := by native_decide

private def menu : System Nat (Timed Nat (Nat × Hold.Gesture)) Nat where
  initial := 0
  step index e := if index < 3 then some ⟨index+1,[e.atTime]⟩ else none

#guard (((Hold.system settings).pipe menu).replay [down 0 0,up 7 0]).any
  fun out => out.state.2 == 3 && out.signals == [3,5,7]
#guard (((Hold.system settings).pipe menu).replay [down 0 0,up 9 0]).isNone

private def presses : List (Hold.Trial Nat String) :=
  [⟨"quick",1,3,0,some 0⟩,⟨"long",1,4,1,none⟩,⟨"scroll",0,9,3,some 3⟩]

#guard (Hold.tune settings .delay presses).toOption.any fun f =>
  f 0 == {delay := 4,period := some ⟨2,by decide⟩} && f 1 == {delay := 4} && f 2 == settings 2
#guard (Hold.tune settings .period [presses[2]]).toOption.any fun f =>
  f 0 == {delay := 3,period := some ⟨3,by decide⟩} && f 1 == settings 1 &&
    Hold.observed f 0 100 9 == some 3
#guard (Hold.tune settings .period [presses[1]]).toOption.any fun f => f 1 == settings 1
#guard (Hold.tune settings .period [⟨"repeat",1,10,2,none⟩]).toOption.isNone
#guard (Hold.tune settings .delay [⟨"bad",0,10,3,some 2⟩]).toOption.isNone
#guard (Hold.tune settings .delay [⟨"instant",0,0,1,none⟩]).toOption.isNone
#guard (Hold.tune settings .delay [⟨"long",1,10^12,0,some 0⟩]).toOption.any
  fun f => (f 1).delay == 10^12 + 1
#guard match Hold.tune settings .delay (presses ++ [⟨"early",1,3,1,none⟩]) with
  | .ok _ => false
  | .error (key,a,b) => key == 1 && a.output == "quick" && b.output == "early"

example {K Id : Type} [DecidableEq K] [Hashable K] (config : K → Hold) (field : Hold.Field)
    (trials : List (Hold.Trial K Id)) :
    Hold.tuneIndexed config field trials = Hold.tune config field trials :=
  Hold.tuneIndexed_eq config field trials

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  (Hold.tuneIndexed settings .period [presses[1],presses[2]]).toOption.any fun f =>
    f 0 == {delay := 3,period := some ⟨3,by decide⟩} && f 1 == settings 1 && f 2 == settings 2

#guard match Hold.tuneIndexed settings .period [⟨"repeat",1,10,2,none⟩] with
  | .error (1,a,b) => a.output == "repeat" && b.output == "repeat" && a.stop == some 1
  | _ => false

-- Key 1 occurs first even though the conflicting trial for key 0 arrives sooner.
#guard
  let extra := [⟨"instant",0,0,1,none⟩,⟨"early",1,3,1,none⟩,⟨"tie",1,3,0,some 0⟩]
  match Hold.tuneIndexed settings .delay (presses ++ extra) with
  | .error (1,a,b) => (a.output,a.first,b.output,b.stop) == ("quick",4,"early",some 4)
  | _ => false

#guard
  let keys := List.range 100000
  let trials : List (Hold.Trial Nat Unit) := keys.map fun k => ⟨(),k+1,k+2,0,some 0⟩
  (Hold.tuneIndexed settings .delay trials).toOption.any fun f =>
    f 0 == settings 0 && keys.all (fun k => (f (k+1)).delay == k+3)

private def checkLimit (k : Nat) (field : Hold.Field) (n duration : Nat) :=
  let rule := field.set (settings k) (n+1)
  let count := Hold.observed (fun _ => rule) k 7 duration
  count.any fun actual => (List.range 6).all fun lo =>
    ([none,some 0,some 1,some 2,some 3,some 4,some 5] : List (Option Nat)).all fun hi =>
      let trial : Hold.Trial Nat Unit := ⟨(),k,duration,lo,hi⟩
      (trial.limit field (settings k)).accepts (n+1) ==
        (lo ≤ actual && hi.all (actual ≤ ·))

example : ([0,1].all fun k => [Hold.Field.delay,.period].all fun f =>
    (List.range 8).all fun n => (List.range 20).all (checkLimit k f n)) = true := by native_decide

private def shared : List (Hold.Trial Nat String) :=
  [⟨"tap",0,3,0,some 0⟩,⟨"hold",0,4,1,some 1⟩,
   ⟨"wait",1,6,1,some 1⟩,⟨"repeat",1,7,2,some 2⟩]

private def initial (_ : Nat) := Hold.repeating 2 2

#guard (Hold.tune initial .delay (shared.map fun t => {t with key := 0})).toOption.isNone
#guard (Hold.tune initial .period shared).toOption.isNone
#guard Hold.tuneRepeating shared 2 2 == some (Hold.repeating 4 3)
#guard Hold.tuneRepeating (shared ++ [⟨"late",0,7,1,some 1⟩]) 2 2 == none
#guard (Band.conflict (Hold.schedule (shared ++ [⟨"late",0,7,1,some 1⟩])).periodLimits).any
  fun (a,b) => a.output == (some "late","hold") && b.output == (some "tap","repeat")
#guard Hold.tuneRepeating ([] : List (Hold.Trial Nat String)) 0 0 == some (Hold.repeating 1 1)
#guard Hold.tuneRepeating ([⟨"slow",0,10^12,0,some 0⟩] : List (Hold.Trial Nat String))
  2 2 == some (Hold.repeating (10^12+1) 2)
#guard Hold.tuneRepeating ([⟨"exact",0,10^12,10^12,some (10^12)⟩] : List (Hold.Trial Nat String))
  100 80 == some (Hold.repeating 1 1)

-- All bounds here are at most six. Seven covers the first tick past
-- every bound, so a larger delay or period cannot improve the result.
private def cross (i j a b : Nat) :=
  let s : Cadence.Schedule Nat := {after := [⟨0,i,a⟩],byTick := [⟨1,j,b⟩]}
  let choices := List.range' 1 7
  let pairs := choices.flatMap fun p => choices.filterMap fun d =>
    if a < d+i*p && d+j*p ≤ b then some (d,p) else none
  let expected := pairs.minOn? fun (d,p) => ((p-4)+(4-p))*10 + (d-3)+(3-d)
  s.fit 3 4 == expected && choices.all fun p =>
    s.periods.accepts p == pairs.any (fun pair => pair.2 == p) &&
      choices.all fun d => (s.delays p).accepts d == pairs.contains (d,p)

example : ((List.range 5).all fun i => (List.range 5).all fun j =>
    (List.range 7).all fun a => (List.range 7).all (cross i j a)) = true := by native_decide

end HoldTest
