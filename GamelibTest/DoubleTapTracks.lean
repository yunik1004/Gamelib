import Gamelib.Interaction.DoubleTapTracks

namespace GamelibTest.DoubleTapTracks
open Gamelib Gamelib.DoubleTap

private def hold (_ : Nat) : Hold := {delay := 5}
private def gap (k : Nat) := if k == 0 then some 3 else some 1
private abbrev Track := KeyTrack Nat Nat

private def a : Track := ⟨0,[⟨0,2,none⟩],0,fun _ => ⟨2,0⟩⟩
private def b : Track := ⟨1,[⟨1,4,none⟩],0,fun _ => ⟨4,0⟩⟩
private def pair : Track := {b with groups := [⟨1,4,some 1⟩]}
private def first : Output Nat := ⟨6,0,.single⟩
private def second : Output Nat := ⟨6,1,.single⟩

private def check (ts : List Track) (events : List (Output Nat)) :=
  match KeyTrack.compare hold gap ts events with
  | .ok d => some d
  | .error _ => none

-- Pending singles with equal deadlines follow release order.
#guard check [b,a] [first,second] == some none
#guard check [a,b] [first,second] == some none
#guard check [a,pair] [⟨5,1,.double⟩,first] == some none
#guard check [a,b] [first] == some (some ⟨1,none,some second⟩)
#guard check [a] [first,second] == some (some ⟨1,some second,none⟩)
#guard check [b,a] [second,first] == some (some ⟨0,some second,some first⟩)
#guard check [] [] == some none

-- Immediate singles with equal release times follow track order.
private def simultaneous (k : Nat) : Track := {a with key := k}
#guard match KeyTrack.compare hold (fun _ => none) [simultaneous 2,a]
    [⟨2,2,.single⟩,⟨2,0,.single⟩] with
  | .ok none => true
  | _ => false

#guard match KeyTrack.audit hold gap [b,a,b] with
  | .error (.duplicate 1) => true
  | _ => false
#guard match KeyTrack.audit hold gap [a,{b with start := 5, durations := fun _ => ⟨5,0⟩}] with
  | .error (.invalid 1 s .overlap) => s.id == 1
  | _ => false
#guard match KeyTrack.audit hold gap [a,{pair with groups := [⟨1,4,some 2⟩]}] with
  | .ok (some (1,d)) => d == ⟨0,some ⟨6,1,.double⟩,some second⟩
  | _ => false

private def fitted (ts : List Track) (extra : List (Trial Nat Nat)) :=
  match KeyTrack.fit hold gap ts extra with
  | .ok next => some ([0,1,2].map next)
  | .error _ => none

#guard fitted [] [] == some [some 3,some 1,some 1]
#guard fitted [a,pair] [⟨2,0,.singleAt 0⟩,⟨3,1,.pair 3⟩] == some [none,some 3,some 1]
#guard fitted [a,pair] [⟨2,1,.singleWithin 1⟩] == none
#guard match KeyTrack.fit hold gap [a,a] [] with
  | .error (.recording (.duplicate 0)) => true
  | _ => false
#guard match KeyTrack.fit hold gap [a,{b with durations := fun _ => ⟨5,0⟩}] [] with
  | .error (.recording (.invalid 1 s .overlap)) => s.id == 1
  | _ => false
#guard match KeyTrack.fit hold gap [a,pair] [⟨2,1,.singleWithin 1⟩] with
  | .error (.conflict x y) => [x.id,y.id].contains 1 && [x.id,y.id].contains 2
  | _ => false
#guard match KeyTrack.fit hold gap [a,a] [⟨2,1,.singleAt 0⟩,⟨3,1,.pair 0⟩] with
  | .error (.conflict _ _) => true
  | _ => false

private def compareKeys (code : Nat) :=
  let make := fun k n =>
    let d := n % 4
    let paired := n.testBit 2
    let groups : List (Group Nat) := if paired then [⟨0,3,some d⟩] else [⟨0,3,none⟩,⟨1,d,none⟩]
    (⟨k,groups,n / 8,fun i => if i == 0 then ⟨3,d⟩ else ⟨d,0⟩⟩ : Track)
  let ts := [make 0 (code % 32),make 1 (code / 32)]
  let correct := ts.all fun t =>
    let raw := Group.inputs t.key (latency (gap t.key)) t.start t.groups
    ((DoubleTap.system hold gap).replay raw).any fun out =>
      out.signals == (Group.forecast t.key (latency (gap t.key)) t.start t.groups).signals
  let agrees := fun tracks =>
    match KeyTrack.audit hold gap tracks with
    | .error _ => false
    | .ok diff => diff.isNone == correct
  let tuned := match tune gap (KeyTrack.trials ts) with
    | .error _ => false
    | .ok next => match KeyTrack.audit hold next ts with
      | .ok none => true
      | _ => false
  agrees ts && agrees ts.reverse && tuned && (fitted ts []).isSome &&
    fitted ts [] == fitted ts.reverse []

example : (List.range 1024).all compareKeys = true := by native_decide

-- A valid track still matches when another track misses its target pair.
#guard match KeyTrack.play hold gap [a,{pair with groups := [⟨1,4,some 2⟩]}] with
  | .ok out => out.signals.filter (Hold.onKey 0) == [first]
  | _ => false

private def staggered : List Track :=
  (List.range 64).map fun k =>
    { key := k
      start := k % 5
      groups := (List.range 32).map fun i => ⟨i,4,if i%2 == 0 then some 2 else none⟩
      durations := fun _ => ⟨3,2⟩ }

private def largeFit :=
  let old := fun (_ : Nat) => some 4
  match KeyTrack.fit hold old staggered [] with
  | .error _ => false
  | .ok next =>
    let keys := staggered.map KeyTrack.key
    let expected := keys.all fun k => next k == some 3
    let repeated := (List.range 4096).all fun i => next (i%64) == some 3
    match KeyTrack.audit hold next staggered with
    | .ok none => expected && repeated && next 64 == some 4
    | _ => false

example : largeFit = true := by native_decide

end GamelibTest.DoubleTapTracks
