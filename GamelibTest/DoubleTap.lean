import Gamelib.Interaction.DoubleTap
import Gamelib.Interaction.DoubleTapTuning
import Gamelib.Interaction.DoubleTapTuning.Indexed

namespace DoubleTapTest
open Gamelib

#guard
  let events : List (DoubleTap.Output Nat) :=
    [⟨0,0,.single⟩,⟨1,1,.hold⟩,⟨2,1,.again⟩] ++ List.replicate 100000 ⟨3,0,.double⟩
  DoubleTap.taps events == 200001

private def config (_ : Nat) : Hold := {delay := 4,period := some ⟨2,by decide⟩}
private def gap : Nat → Option Nat
  | 0 => some 3
  | 1 => some 1
  | _ => none

private def down (t k : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.key ⟨k,true⟩⟩
private def up (t k : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.key ⟨k,false⟩⟩
private def tap (t k : Nat) := [down t k,up t k]
private def read (xs : Timeline Nat (Hold.Input Nat)) :=
  ((DoubleTap.system config gap).replay xs).map fun out =>
    (out.state.2.map (fun p => (p.atTime,p.event)),out.signals.map fun e => (e.atTime,e.event))

#guard read (tap 0 0) == some ([(4,0)],[])
#guard read (tap 0 0 ++ [⟨3,.tick⟩]) == some ([(4,0)],[])
#guard read (tap 0 0 ++ [⟨4,.tick⟩]) == some ([],[(4,0,.single)])
#guard read (tap 0 0 ++ tap 3 0) == some ([],[(3,0,.double)])
#guard read (tap 0 0 ++ tap 4 0) == some ([(8,0)],[(4,0,.single)])
#guard read (tap 0 0 ++ [down 2 0,up 5 0]) == some ([(9,0)],[(4,0,.single)])
#guard read (tap 0 0 ++ tap 1 0 ++ tap 2 0 ++ [⟨6,.tick⟩]) ==
  some ([],[(1,0,.double),(6,0,.single)])
#guard read (tap 0 0 ++ tap 1 1 ++ tap 2 2 ++ [⟨8,.tick⟩]) ==
  some ([],[(2,2,.single),(3,1,.single),(4,0,.single)])
#guard read (tap 0 0 ++ tap 1 1 ++ tap 2 0 ++ tap 2 1) ==
  some ([],[(2,0,.double),(2,1,.double)])
#guard read (tap 0 0 ++ tap 2 1 ++ [⟨4,.tick⟩]) ==
  some ([],[(4,0,.single),(4,1,.single)])
#guard read (tap 0 0 ++ [down 0 0,up 8 0]) ==
  some ([],[(4,0,.single),(4,0,.hold),(6,0,.again),(8,0,.again)])
#guard read ([down 0 0] ++ tap 3 1 ++ [⟨8,.tick⟩]) ==
  some ([],[(4,0,.hold),(5,1,.single),(6,0,.again),(8,0,.again)])
#guard read (tap 0 0 ++ [down 1 1,⟨10,.cancel⟩,up 11 1] ++ tap 12 0) ==
  some ([(16,0)],[])
#guard read (tap 5 0 ++ [⟨4,.cancel⟩]) == none

private def isolated (k : Nat) (xs : Timeline Nat (Hold.Input Nat)) :=
  read (xs.map (Hold.isolateInput k))

-- Expirations on the same tick precede the hold. A later cancellation
-- discards the repeat that would otherwise be due at tick 6.
private def tied := tap 0 0 ++ [down 0 0] ++ tap 2 1 ++ [down 4 2,⟨6,.cancel⟩]
#guard read tied == some ([],[(4,0,.single),(4,1,.single),(4,0,.hold)])
#guard isolated 0 tied == some ([],[(4,0,.single),(4,0,.hold)])
#guard isolated 1 tied == some ([],[(4,1,.single)])
#guard isolated 0 (tap 0 0 ++ tap 1 1) == some ([(4,0)],[])
#guard isolated 1 (tap 0 0 ++ tap 1 1 ++ tap 2 1) == some ([],[(2,1,.double)])
#guard isolated 2 [down 4 0,up 3 0] == none

private def checkIsolation (code : Nat) :=
  let events := fun t => [down t 0,up t 0,down t 1,up t 1,down t 2,up t 2,⟨t,.tick⟩,⟨t,.cancel⟩]
  let changes := [0,1,3,8].zipIdx.map fun (t,i) =>
    (events t).getD (code / 8^i % 8) ⟨t,.tick⟩
  let raw := tap 0 0 ++ tap 0 1 ++ changes
  let sys := DoubleTap.system config gap
  let full := sys.replay raw
  [0,1,2].all fun k =>
    let expected := full.map fun c =>
      (DoubleTap.isolateState k c.state,c.signals.filter (Hold.onKey k))
    let actual := (sys.replay (raw.map (Hold.isolateInput k))).map fun c => (c.state,c.signals)
    actual == expected

example : (List.range (8^4)).all checkIsolation = true := by native_decide

private def compare (n x y z : Nat) :=
  let sys := DoubleTap.system config (fun _ => some n)
  let a := x
  let b := a+y
  let c := b+z
  let deadline := fun t => t+n+1
  let expected : List (Nat × DoubleTap.Gesture) :=
    if x ≤ n then
      if z ≤ n then [(a,.double),(c,.double)]
      else [(a,.double),(deadline b,.single),(deadline c,.single)]
    else if y ≤ n then [(deadline 0,.single),(b,.double),(deadline c,.single)]
    else if z ≤ n then [(deadline 0,.single),(deadline a,.single),(c,.double)]
    else [(deadline 0,.single),(deadline a,.single),(deadline b,.single),(deadline c,.single)]
  let check := fun (dense : Bool) =>
    let inputs := [0,a,b,c].flatMap fun t =>
      if dense then tap t 0 ++ [⟨t,.tick⟩] else tap t 0
    (sys.replay (inputs ++ [⟨deadline c,.tick⟩])).any fun out =>
      out.state.2.isEmpty && out.signals.map (fun e => (e.atTime,e.event.2)) == expected
  check false && check true

example : ((List.range 6).all fun n => (List.range 8).all fun x =>
    (List.range 8).all fun y => (List.range 8).all (compare n x y)) = true := by native_decide

private abbrev Trial := DoubleTap.Trial Nat Nat

#guard DoubleTap.gapForLatency 0 == none
#guard DoubleTap.gapForLatency 1 == some 0
#guard DoubleTap.gapForLatency (10^30+1) == some (10^30)

private def trials : List Trial :=
  [⟨0,0,.pair 3⟩,⟨1,1,.pair 2⟩,⟨2,2,.pair 0⟩]
#guard DoubleTap.firstFailedTrial? gap trials == some ⟨1,1,.pair 2⟩
#guard DoubleTap.firstFailedTrial? gap trials.reverse == some ⟨2,2,.pair 0⟩
#guard DoubleTap.firstFailedTrial? gap (trials.take 1) == none
#guard DoubleTap.firstFailedTrial? gap ([] : List Trial) == none

private def fitted (trials : List Trial) :=
  match DoubleTap.tune gap trials with
  | .ok out => some ([0,1,2,3].map out)
  | .error _ => none

#guard fitted [] == some [some 3,some 1,none,none]
#guard fitted [⟨0,0,.separate 0⟩,⟨1,1,.singleWithin 1⟩,⟨2,2,.pair 0⟩] ==
  some [none,some 0,some 0,none]
#guard fitted [⟨1,0,.pair 4⟩,⟨2,0,.separate 5⟩,⟨3,0,.singleWithin 5⟩] ==
  some [some 4,some 1,none,none]
#guard fitted [⟨0,0,.pair (10^30)⟩] == some [some (10^30),some 1,none,none]

#guard fitted [⟨1,0,.singleAt 0⟩,⟨2,1,.singleAt 1⟩] == some [none,some 0,none,none]
#guard fitted [⟨1,0,.singleAt 2⟩,⟨2,0,.singleAt 3⟩] == none

-- Both keys conflict. The first key keeps priority even though the other
-- conflict closes earlier. Equal lower bounds keep the first trial.
private def conflicts : List Trial :=
  [⟨0,9,.separate 3⟩,⟨1,1,.pair 2⟩,⟨2,1,.singleAt 2⟩,⟨3,9,.pair 3⟩,⟨4,9,.pair 3⟩]
#guard match DoubleTap.tuneIndexed gap conflicts, DoubleTap.tune gap conflicts with
  | .error pair, .error expected => pair == expected &&
      pair == (⟨3,9,.pair 3⟩,⟨0,9,.separate 3⟩)
  | _, _ => false

#guard match DoubleTap.tuneIndexed gap [⟨0,0,.singleAt 0⟩,⟨1,2,.pair 0⟩] with
  | .ok out => out 0 == none && out 1 == some 1 && out 2 == some 0
  | _ => false

#guard
  let keys := List.range 20000
  let rows : List Trial := keys.flatMap fun k => [⟨k,k,.pair k⟩,⟨k,k,.separate (k+1)⟩]
  match DoubleTap.tuneIndexed gap rows with
  | .ok out => out 20000 == none && keys.all fun k => out k == some k
  | _ => false

private def meets (g : Option Nat) (t : Trial) :=
  let sys := DoubleTap.system config (fun _ => g)
  let run := fun (inputs : Timeline Nat (Hold.Input Nat)) => (sys.replay inputs).map fun out =>
    (out.state.2.isEmpty,out.signals.map fun e => e.event.2)
  let tick := fun d => (⟨d,.tick⟩ : Timed Nat (Hold.Input Nat))
  let pair := fun d => run (tap 0 0 ++ tap d 0 ++ [tick (d+6)])
  match t.want with
  | .pair d => pair d == some (true,[DoubleTap.Gesture.double])
  | .separate d => pair d == some (true,[DoubleTap.Gesture.single,DoubleTap.Gesture.single])
  | .singleWithin d => run (tap 0 0 ++ [tick d]) == some (true,[DoubleTap.Gesture.single])
  | .singleAt d =>
    (sys.replay (tap 0 0 ++ [tick 6])).any fun (out : Change (DoubleTap.State Nat) (DoubleTap.Output Nat)) =>
      out.signals == ([⟨d,0,.single⟩] : List (DoubleTap.Output Nat))

private def compareFit (code : Nat) :=
  let trial := fun (i : Nat) =>
    let d := i % 5
    (⟨i,0,match i / 5 with
      | 0 => .pair d
      | 1 => .separate d
      | 2 => .singleWithin d
      | _ => .singleAt d⟩ : Trial)
  let trials := [trial (code % 20),trial (code / 20)]
  let settings := none :: (List.range 5).map some
  let valid := settings.filter fun g => trials.all (meets g)
  settings.all fun old =>
    (DoubleTap.firstFailedTrial? (fun _ => old) trials == trials.find? (fun t => !(meets old t))) &&
    match DoubleTap.tune (fun _ => old) trials with
    | .error (a,b) => valid.isEmpty && trials.contains a && trials.contains b &&
        settings.all fun g => !(meets g a && meets g b)
    | .ok out => valid.contains (out 0) && out 1 == old &&
        valid.all fun g => decide (DoubleTap.distance (out 0) old ≤ DoubleTap.distance g old)

example : (List.range 400).all compareFit = true := by native_decide

open Gamelib.DoubleTap.Group

private abbrev Group := DoubleTap.Group Nat

private def triple : List Group := [⟨0,0,some 0⟩,⟨1,0,none⟩]
#guard trialsFor 0 triple == [⟨0,0,.pair 0⟩]
#guard inputs 0 1 0 triple == tap 0 0 ++ tap 0 0 ++ tap 0 0 ++ [⟨1,.tick⟩]
#guard trialsFor 0 ([] : List Group) == []
#guard trialsFor 0 [⟨0,17,none⟩] == []
#guard fitted (trialsFor 0 [⟨0,0,none⟩,⟨1,0,some 0⟩]) == none
#guard fitted (trialsFor 0 triple ++ trialsFor 0 [⟨2,0,none⟩,⟨3,0,none⟩]) == none
#guard fitted (trialsFor 0 [⟨0,5,none⟩,⟨1,3,some 2⟩,⟨2,0,none⟩]) ==
  some [some 2,some 1,none,none]

-- Each group starts after 0, 1 or 2 ticks. A second release is optional.
private def compareGroups (code : Nat) :=
  let groups : List Group := (List.range 3).map fun i =>
    let n := code / 12^i
    ⟨i,n % 3,([none,some 0,some 1,some 2][n / 3 % 4]!)⟩
  let settings := [none,some 0,some 1,some 2,some 3]
  let valid := settings.filter fun g =>
    let raw := inputs 0 5 7 groups
    ((DoubleTap.system config (fun _ => g)).replay raw).any fun out =>
      out.state.2.isEmpty && out.signals.map (fun e => e.event.2) == groups.map kind
  let exactTimes := settings.all fun g =>
    let wait := DoubleTap.latency g
    let raw := inputs 0 wait 7 groups
    let actual := DoubleTap.fromIdle config (fun _ => g) 7 raw
    let expected := forecast 0 wait 7 groups
    (actual.any fun out => out.state == expected.state && out.signals == expected.signals) == valid.contains g
  exactTimes && match DoubleTap.tune gap (trialsFor 0 groups) with
  | .ok next => valid.getLast? == some (next 0)
  | .error (a,b) => valid.isEmpty && a.id != b.id

example : (List.range (12^3)).all compareGroups = true := by native_decide

private def sequence : List Group := [⟨0,3,none⟩,⟨1,5,some 2⟩]
private def lengths (id : Nat) : Durations :=
  if id == 0 then ⟨3,0⟩ else ⟨3,2⟩

-- The pending single expires at tick 7 while the next key is down.
#guard match recording config gap 0 lengths sequence 0 with
  | .error _ => false
  | .ok raw =>
    raw == [down 0 0,up 3 0,down 5 0,up 8 0,down 8 0,up 10 0,⟨14,.tick⟩] &&
      read raw == some ([],[(7,0,.single),(10,0,.double)])

private def failure (gs : List Group) (ds : Nat → Durations) :=
  match recording config gap 0 ds gs 0 with
  | .error (s,why) => some (s.id,s.second,why)
  | .ok _ => none

#guard failure sequence (fun _ => ⟨1,3⟩) == some (1,true,.overlap)
#guard failure [⟨0,4,none⟩,⟨1,1,none⟩] (fun _ => ⟨4,0⟩) == some (0,false,.hold)
#guard failure [⟨0,1,some 4⟩] (fun _ => ⟨1,4⟩) == some (0,true,.hold)
#guard failure [⟨0,3,none⟩] (fun _ => ⟨4,0⟩) == some (0,false,.overlap)
#guard failure [] lengths == none
#guard read [down 0 0,up 4 0] == some ([],[(4,0,.hold)])

private def varyDurations (code : Nat) :=
  let digit := fun i => code / 5^i % 5
  let d := digit 0
  let e := digit 1
  let x := digit 2
  let y := digit 3
  let z := digit 4
  let ds := fun (i : Nat) => if i == 0 then Durations.mk x 0 else Durations.mk y z
  let gs : List Group := [⟨0,4,none⟩,⟨1,d,some e⟩]
  let valid := x < 4 && y ≤ d && y < 4 && z ≤ e && z < 4
  [none,some 0,some 1,some 2,some 3].all fun g =>
    let wait := DoubleTap.latency g
    let setting := fun (_ : Nat) => g
    match recording config setting 0 ds gs 0 with
    | .error _ => !valid
    | .ok raw =>
      let run := fun path => ((DoubleTap.system config setting).replay path).map
        fun result => (result.state,result.signals)
      valid && run raw == run (inputs 0 wait 0 gs)

example : (List.range (5^5)).all varyDurations = true := by native_decide

private def tick (t : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.tick⟩

#guard DoubleTap.compact ([] : Timeline Nat (Hold.Input Nat)) == []
#guard DoubleTap.compact [tick 0,tick 1,tick 1,tick 4] == [tick 4]
#guard DoubleTap.compact [tick 3,tick 2,up 4 1] == [tick 3,tick 2,up 4 1]
#guard DoubleTap.compactFrom 4 [tick 3,tick 5] == [tick 3,tick 5]
#guard DoubleTap.compact [down 0 0,tick 1,tick 4,up 4 0] == [down 0 0,up 4 0]
#guard DoubleTap.compact (tap 0 0 ++ [tick 1,tick 4,⟨5,.cancel⟩]) ==
  tap 0 0 ++ [tick 4,⟨5,.cancel⟩]
#guard read (tap 0 0 ++ [tick 4,⟨5,.cancel⟩]) == some ([],[(4,0,.single)])
#guard read (tap 0 0 ++ [⟨5,.cancel⟩]) == some ([],[])

-- Each pair starts at the preceding single's deadline and closes at the last allowed tick.
private def longRecording (n : Nat) : Bool :=
  let groups : List Group := (List.range (2*n+1)).map fun i =>
    ⟨i,4,if i%2 == 0 then none else some 3⟩
  let durations := fun (_ : Nat) => Durations.mk 2 1
  let ss := strokes durations groups
  let raw := inputs 0 4 7 groups
  let endTick := 7 + n*11 + 8
  let predicted := forecast 0 4 7 groups
  let expected : List Trial := (List.range n).flatMap fun i =>
    [⟨2*i,0,.separate 4⟩,⟨2*i+1,0,.pair 3⟩]
  let bad := fun i => if i == 2*n then Durations.mk 4 0 else durations i
  trialsFor 0 groups == expected && ss.length == 3*n+1 &&
    raw == Stroke.instant 0 4 7 ss && raw.getLast? == some (tick endTick) &&
    predicted.state.1.now == endTick && predicted.signals.getLast? == some ⟨endTick,0,.single⟩ &&
    failure groups bad == some (2*n,false,.hold) &&
    match recording config gap 0 durations groups 7 with
    | .error _ => false
    | .ok path =>
      (Stroke.record 0 4 4 7 ss).toOption == some path &&
      ((DoubleTap.system config gap).replay path).any fun out =>
        out.state == predicted.state && out.signals == predicted.signals

example : longRecording 10000 = true := by native_decide

private def checkCompact (code : Nat) :=
  let event := fun t n => match n % 6 with
    | 0 => down t 0
    | 1 => up t 0
    | 2 => down t 1
    | 3 => up t 1
    | 4 => tick t
    | _ => ⟨t,.cancel⟩
  let sys := DoubleTap.system config gap
  let run := fun raw => (sys.replay raw).map fun out => (out.state,out.signals)
  let changes := [0,2,4,6,8].zipIdx.flatMap fun (t,i) =>
    [tick t,event t (code / 6^i),tick (t+1)]
  let raw := tap 0 0 ++ tap 0 1 ++ changes
  let short := DoubleTap.compact raw
  let holdRun := fun xs => ((Hold.system config).replay xs).map fun out => (out.state,out.signals)
  run raw == run short && DoubleTap.compact short == short &&
    holdRun raw == holdRun short && Hold.compact raw == short &&
    short.filter Hold.nonTick == raw.filter Hold.nonTick

example : (List.range (6^5)).all checkCompact = true := by native_decide
example : DoubleTap.compact ((List.range 100000).map tick) = [tick 99999] := by native_decide

end DoubleTapTest
