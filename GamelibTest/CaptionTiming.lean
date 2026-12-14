import Gamelib.Presentation.CaptionSchedule
import Gamelib.Presentation.CaptionTiming
import Gamelib.Presentation.CaptionPanel

namespace GamelibTest.CaptionTiming
open Gamelib

private def clips : List (Booking Bool Nat) := [
  ⟨false,1,⟨0,10,by decide⟩⟩, ⟨true,1,⟨1,9,by decide⟩⟩,
  ⟨true,2,⟨6,8,by decide⟩⟩, ⟨true,1,⟨6,8,by decide⟩⟩,
  ⟨true,1,⟨8,12,by decide⟩⟩]
private def pool : VoicePool Nat := ⟨1,id⟩
private def fade (v : VoicePool.Voice Nat) : Fade :=
  if v.index == 1 then ⟨4,4⟩ else {}
private def text (v : VoicePool.Voice Nat) : Option String :=
  if v.task == 2 then none else if v.index == 1 then some "abcdefg" else some "hi"
private def rows (lead linger : Nat) :=
  Caption.timeRows pool true clips text String.length fade (fun _ => 1/2) lead linger
private def spans (cs : List (Caption String)) :=
  cs.map fun c => (c.booking,c.content,c.slot.start,c.slot.stop)

#guard spans (rows 2 2) == [(1,"abcdefg",1,8),(4,"hi",8,12)]
#guard spans (rows 1 1) == [(1,"abcdefg",2,7),(4,"hi",8,12)]
#guard (Caption.readingShortfalls String.length (rows 1 1)).map
  (fun (c,n) => (c.booking,n)) == [(1,2)]
#guard (Caption.readingShortfalls String.length (rows 2 2)).isEmpty
#guard (Caption.auditGain (rows 1 1) pool true clips fade (fun _ => 1/2)
  (fun v => (text v).isSome) 1 1).ok
#guard (Caption.timeRows pool true clips text String.length fade (fun _ => 2) 2 2).isEmpty
#guard (Caption.timeRows {pool with limit := 0} true clips text String.length fade
  (fun _ => 0) 2 2).isEmpty

private def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

#guard panel.check (rows 2 2) 7
#guard !(panel.check (rows 1 1) 7)
-- Extending the end first can crowd a later row on a single-line panel.
#guard !(panel.check (rows 2 3) 7)

private def compare (start len lead linger reading : Nat) : Bool :=
  let w : Window := ⟨start,start+len+1,by omega⟩
  let chosen := Caption.readingWindow w lead linger reading
  let candidates := (List.range (min start lead + 1)).flatMap fun earlier =>
    (List.range (linger+1)).map fun later => (start-earlier,w.stop+later)
  let score := fun (x : Nat × Nat) =>
    let duration := x.2 - x.1
    ((reading-duration)*(w.stop+linger+1)+duration)*(start+1)+(start-x.1)
  candidates.minOn? score == some (chosen.start,chosen.stop)

example : ((List.range 4).all fun start => (List.range 4).all fun len =>
    (List.range 4).all fun lead => (List.range 4).all fun linger =>
      (List.range 10).all (compare start len lead linger)) = true := by native_decide

#guard (panel.retime 2 3 7 (rows 0 0)).any fun out =>
  spans out == [(1,"abcdefg",1,8),(4,"hi",8,12)] && panel.check out 7 &&
    (Caption.auditGain out pool true clips fade (fun _ => 1/2)
      (fun v => (text v).isSome) 2 3).ok
#guard (panel.retime 1 3 7 (rows 0 0)).isNone
#guard (panel.retime 2 3 6 (rows 0 0)).isNone
#guard (panel.retime 0 0 0 []).any List.isEmpty
#guard ({panel with limit := 2}.retime 1 3 7 (rows 0 0)).isSome
#guard (panel.retime 0 0 7 (rows 2 2).reverse).any fun out =>
  spans out == (spans (rows 2 2)).reverse

-- Compare every permitted start and stop for both captions, including
-- longer windows that the search discards.
private def allTimes (r : Caption String) (lead linger : Nat) :=
  (List.range (min lead r.slot.start + 1)).flatMap fun i =>
    (List.range (linger+1)).map fun j =>
      {r with slot := ⟨r.slot.start-i,r.slot.stop+j,by have := r.slot.ordered; omega⟩}

private def joint (gap lead linger width limit : Nat) : Bool :=
  let a : Caption String := ⟨0,"abc",⟨2,3,by decide⟩⟩
  let b : Caption String := ⟨1,"hi",⟨gap+2,gap+3,by omega⟩⟩
  let p := {panel with limit}
  let expected := (allTimes a lead linger).any fun x =>
    (allTimes b lead linger).any fun y => p.check [x,y] width
  match p.retime lead linger width [a,b] with
  | none => !expected
  | some out => expected && p.check out width && out.map (·.booking) == [0,1]

example : ((List.range 5).all fun gap => (List.range 3).all fun lead =>
    (List.range 3).all fun linger => (List.range 4).all fun width =>
      (List.range 4).all (joint gap lead linger width)) = true := by native_decide

private def track (locale : String) : Except String (List (Caption String)) :=
  if locale == "missing" then .error "absent message"
  else if locale == "empty" then .ok []
  else .ok [⟨1,if locale == "long" then "abcdefg" else "abc",⟨3,6,by decide⟩⟩,
    ⟨4,"hi",⟨8,12,by decide⟩⟩]

private def shared := Caption.Panel.sharedRetime 2 3 (fun _ => panel) track

#guard match shared ["short","long","short"] 1000000000 with
  | .sized 7 [(a,xs),(b,ys),(c,zs)] =>
    [a,b,c] == ["short","long","short"] && spans xs == spans zs &&
    spans xs == [(1,"abc",3,6),(4,"hi",8,12)] &&
    spans ys == [(1,"abcdefg",1,8),(4,"hi",8,12)]
  | _ => false

#guard match shared ["long","missing","short","long"] 3 with
  | .blocked [("long",.ok _),("missing",.error "absent message"),("long",.ok _)] => true
  | _ => false
#guard match shared ["empty"] 0 with
  | .sized 0 [("empty",[])] => true
  | _ => false
#guard match shared [] 0 with
  | .empty => true
  | _ => false
#guard match Caption.Panel.sharedRetime 1 3 (fun _ => panel) track ["long"] 100 with
  | .blocked [("long",.ok _)] => true
  | _ => false
#guard panel.minimumRetimedWidth 2 3 (rows 0 0) 7 == some 7
#guard panel.minimumRetimedWidth 2 3 (rows 0 0) 6 == none

-- Compare the shared binary search to checking every width and locale.
private def compareShared (lead linger screen : Nat) (twoLines : Bool) :=
  let locales := ["short","long"]
  let panels := fun (l : String) =>
    {panel with limit := if twoLines && l == "long" then 2 else 1}
  let expected := (List.range (screen+1)).find? fun w => locales.all fun l =>
    ((panels l).retime lead linger w ((track l).toOption.getD [])).isSome
  match Caption.Panel.sharedRetime lead linger panels track locales screen with
  | .sized w ts => expected == some w && ts.map Prod.fst == locales &&
      ts.all fun (l,rs) => (panels l).check rs w
  | .blocked _ => expected.isNone
  | .empty => false

example : ((List.range 4).all fun lead => (List.range 4).all fun linger =>
    (List.range 9).all fun screen => [false,true].all (compareShared lead linger screen)) = true := by
  native_decide

-- The first locale needs the gap for its first cue, the second for its last.
private def cues : List (Caption Bool) :=
  [⟨0,false,⟨0,1,by decide⟩⟩,⟨1,true,⟨2,3,by decide⟩⟩]

private def versions (lines : Nat) :=
  let p := {panel with limit := lines}
  [p.onContent (fun last : Bool => if last then "x" else "ab"),
   p.onContent (fun last : Bool => if last then "abc" else "x")]

#guard (versions 1).all fun p => (p.retime 1 1 3 cues).isSome
#guard (Caption.Panel.retimeTogether 1 1 (versions 1) 3 cues).isNone
#guard (Caption.Panel.minimumTogether 1 1 (versions 2) cues 2).isNone
#guard (Caption.Panel.minimumTogether 1 1 (versions 2) cues 1000000000).any fun (w,out) =>
  w == 3 && out.map (fun r => (r.content,r.slot.start,r.slot.stop)) ==
    [(false,0,2),(true,1,4)]
#guard (Caption.Panel.minimumTogether 1 1 ([] : List (Caption.Panel Bool Char)) cues 0).any
  fun (w,out) => w == 0 && out.map (·.slot.start) == [0,2]

private def compareSync (lead linger lines screen : Nat) :=
  let panels := versions lines
  let a : Caption String := ⟨0,"",⟨0,1,by decide⟩⟩
  let b : Caption String := ⟨1,"",⟨2,3,by decide⟩⟩
  let expected := (List.range (screen+1)).find? fun w =>
    (allTimes a lead linger).any fun x => (allTimes b lead linger).any fun y =>
      panels.all fun p => p.check [⟨0,false,x.slot⟩,⟨1,true,y.slot⟩] w
  match Caption.Panel.minimumTogether lead linger panels cues screen with
  | none => expected.isNone
  | some (w,rows) => expected == some w && panels.all fun p => p.check rows w

example : ((List.range 3).all fun lead => (List.range 3).all fun linger =>
    (List.range 4).all fun lines => (List.range 5).all (compareSync lead linger lines)) = true := by
  native_decide

end GamelibTest.CaptionTiming
