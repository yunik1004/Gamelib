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

private def original : List (Caption String) :=
  [⟨9,"a",⟨3,6,by decide⟩⟩,⟨9,"b",⟨7,9,by decide⟩⟩]
private def edited : List (Caption String) :=
  [⟨9,"a",⟨0,6,by decide⟩⟩,⟨9,"b",⟨6,13,by decide⟩⟩]

#guard (Caption.Panel.auditTiming original edited).toOption == some (3,4)
#guard (Caption.Panel.auditTiming (C := String) [] []).toOption == some (0,0)
#guard decide (Caption.Panel.Retimed 3 4 original edited)
#guard !decide (Caption.Panel.Retimed 2 4 original edited)
#guard !decide (Caption.Panel.Retimed 3 3 original edited)
#guard !decide (Caption.Panel.Retimed 3 4 original edited.reverse)
#guard !decide (Caption.Panel.Retimed 3 4 original edited.tail)
#guard decide (panel.Fits edited 1)
#guard !decide (panel.Fits edited 0)
#guard decide (panel.CanRetime 2 3 (rows 0 0) 7)
#guard !decide (panel.CanRetime 1 3 (rows 0 0) 7)

private def errorAt (ys : List (Caption String)) :=
  match Caption.Panel.auditTiming original ys with
  | .ok _ => none
  | .error failure => some failure

#guard errorAt (edited.take 1) == some (1,.missing)
#guard errorAt (edited ++ edited) == some (2,.extra)
#guard errorAt edited.reverse == some (0,.content)
#guard errorAt [⟨0,"b",⟨4,5,by decide⟩⟩] == some (0,.booking)
#guard errorAt [⟨9,"a",⟨4,5,by decide⟩⟩] == some (0,.startsLate)
#guard errorAt [⟨9,"a",⟨2,6,by decide⟩⟩,⟨9,"b",⟨7,8,by decide⟩⟩] == some (1,.endsEarly)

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

-- Either occurrence can set each maximum. Duplicate booking IDs do not merge.
private def compareMargins :=
  let a : Caption String := ⟨9,"a",⟨3,6,by decide⟩⟩
  let b : Caption String := ⟨9,"b",⟨7,9,by decide⟩⟩
  (allTimes a 3 3).all fun x => (allTimes b 3 3).all fun y =>
    let want := (max (3-x.slot.start) (7-y.slot.start),max (x.slot.stop-6) (y.slot.stop-9))
    (Caption.Panel.auditTiming original [x,y]).toOption == some want &&
      (List.range 4).all fun lead => (List.range 4).all fun linger =>
        decide (Caption.Panel.Retimed lead linger original [x,y]) ==
          (want.1 ≤ lead && want.2 ≤ linger)

#guard compareMargins

-- Compare a nonmonotone per-row constraint with all permitted placements.
private def constrained (lead linger gap mask : Nat) :=
  let a : Caption String := ⟨0,"a",⟨2,3,by decide⟩⟩
  let b : Caption String := ⟨1,"bb",⟨gap,gap+1,by omega⟩⟩
  let allow := fun r : Caption String => mask.testBit ((r.slot.start+r.slot.stop+r.booking)%4)
  let expected := (allTimes a lead linger).any fun x =>
    (allTimes b lead linger).any fun y => allow x && allow y && panel.check [x,y] 2
  let actual := Caption.Panel.retimeWhere lead linger [panel] 2 allow [a,b]
  match actual with
  | none => !expected
  | some out => expected && out.all allow && panel.check out 2 &&
      decide (Caption.Panel.Retimed lead linger [a,b] out)

example : ((List.range 3).all fun lead => (List.range 3).all fun linger =>
    (List.range 6).all fun gap => (List.range 16).all (constrained lead linger gap)) = true :=
  by native_decide

private def joint (gap lead linger width limit : Nat) : Bool :=
  let a : Caption String := ⟨0,"abc",⟨2,3,by decide⟩⟩
  let b : Caption String := ⟨1,"hi",⟨gap+2,gap+3,by omega⟩⟩
  let p := {panel with limit}
  let expected := (allTimes a lead linger).any fun x =>
    (allTimes b lead linger).any fun y => p.check [x,y] width
  let best := p.minimumRetimed lead linger [a,b] width
  let first := (List.range (width+1)).findSome? fun w =>
    (p.retime lead linger w [a,b]).map fun out => (w,spans out)
  if best.map (fun (w,out) => (w,spans out)) != first then false else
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

#guard decide (Caption.Panel.FitsAll (fun _ => panel) track ["short"] 7)
#guard !decide (Caption.Panel.FitsAll (fun _ => panel) track ["long"] 7)
#guard decide (Caption.Panel.CanShare 2 3 (fun _ => panel) track ["short","long"] 7)
#guard !decide (Caption.Panel.CanShare 2 3 (fun _ => panel) track ["missing"] 7)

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

#guard (panel.minimumRetimed 0 0 [] 0).any fun (w,out) => w == 0 && out.isEmpty
#guard (panel.minimumRetimed 2 3 (rows 0 0) 6).isNone
#guard (panel.minimumRetimed 2 3 (rows 0 0) (10^30)).any fun (w,out) =>
  w == 7 && spans out == [(1,"abcdefg",1,8),(4,"hi",8,12)]

-- Compare the shared binary search to checking every width and locale.
private def compareShared (lead linger screen : Nat) (twoLines : Bool) :=
  let locales := ["short","long"]
  let panels := fun (l : String) =>
    {panel with limit := if twoLines && l == "long" then 2 else 1}
  let expected := (List.range (screen+1)).find? fun w => locales.all fun l =>
    ((panels l).retime lead linger w ((track l).toOption.getD [])).isSome
  match Caption.Panel.sharedRetime lead linger panels track locales screen with
  | .sized w ts => expected == some w && ts.map Prod.fst == locales &&
      ts.all fun (l,rs) => (panels l).check rs w &&
        ((panels l).retime lead linger w ((track l).toOption.getD [])).map spans == some (spans rs)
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

#guard !decide (Caption.Panel.CanSynchronize 1 1 (versions 1) cues 3)
#guard decide (Caption.Panel.CanSynchronize 1 1 (versions 2) cues 3)
#guard decide (Caption.Panel.CanRetimeWhere 1 1 (versions 2) (fun _ => true) cues 3)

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

private def narrow : Caption.Panel String Char where
  tokens := String.toList
  limit := 1
  measure := List.length
  ticks s := if s == "slow" then 4 else 2

private def spaced (i : Nat) (s : String) : Caption String :=
  ⟨i,s,⟨3*i+1,3*i+2,by omega⟩⟩

-- Each of the first 400 rows has two choices. No choice fixes these suffixes.
private def prefixRows := (List.range 400).map fun i => spaced i "a"
#guard (narrow.retime 1 1 1 prefixRows).any fun r => r.length == 400
#guard (narrow.retime 1 1 1 (prefixRows ++ [spaced 400 "ab"])).isNone
#guard (narrow.retime 1 1 4 (prefixRows ++ [spaced 400 "slow"])).isNone
#guard (narrow.retime 1 1 1 (prefixRows ++
  [⟨400,"a",⟨0,1,by decide⟩⟩])).isNone

-- A later row can force the first choice to use lead instead of linger.
#guard (narrow.retime 1 1 1 [spaced 0 "a",⟨1,"a",⟨2,4,by decide⟩⟩]).any fun rs =>
  rs.map (fun r => (r.slot.start,r.slot.stop)) == [(0,2),(2,4)]

-- Only the second of 500,001 starts is needed. Stop exactly at the next cue.
private def manyStarts : Caption.Panel String Char :=
  {narrow with ticks := fun s => if s == "a" then 500001 else 1}

private def placements (linger next : Nat) :=
  (manyStarts.retime 500000 linger 1
    [⟨0,"a",⟨500000,500001,by decide⟩⟩,⟨1,"b",⟨next,next+1,by omega⟩⟩]).map
      fun rs => rs.map fun r => (r.slot.start,r.slot.stop)

#guard placements 500000 1000000 == some [(499999,1000000),(1000000,1000001)]
-- With two ticks of linger the scan begins at a nonzero lead.
#guard placements 2 500002 == some [(1,500002),(500002,500003)]
#guard placements 2 500001 == some [(0,500001),(500001,500002)]

-- The second panel rules out every positive linger, even with unsorted input.
private def billion : Caption.Panel String Char :=
  {narrow with ticks := fun s => if s == "a" then 1000000001 else 1}
private def widePanel := {billion with limit := 2}
private def longRow : Caption String := ⟨0,"a",⟨1000000000,1000000001,by decide⟩⟩
private def nextRow : Caption String := ⟨1,"b",⟨1000000001,1000000002,by decide⟩⟩
private def starts (ps : List (Caption.Panel String Char)) (rs : List (Caption String)) :=
  (Caption.Panel.retimeTogether 1000000000 1000000000 ps 1 rs).map fun out =>
    out.map fun r => (r.booking,r.slot.start)

#guard starts [widePanel,billion] [longRow,nextRow] == some [(0,0),(1,1000000001)]
#guard starts [billion,widePanel] [nextRow,longRow] == some [(1,1000000001),(0,0)]
#guard starts [widePanel] [longRow,nextRow] == some [(0,1000000000),(1,1000000001)]
-- Two mandatory lines together leave no room for the current cue.
#guard starts [widePanel] [longRow,nextRow,nextRow] ==
  some [(0,0),(1,1000000001),(1,1000000001)]

-- One language needs both timing margins for "b". Only the other language
-- limits the panel to one line, so its "a" must move earlier.
private def longSecond := {widePanel with ticks := fun s => if s == "b" then 2000000001 else 1}
private def secondAt (t : Nat) : Caption String := ⟨1,"b",⟨t,t+1,by omega⟩⟩

-- The second caption needs the full allowed interval. Reject it before
-- enumerating a billion possible start times for the first caption.
#guard Caption.Panel.checkMandatory 1000000000 1000000000 [widePanel,longSecond] 1
  [longRow,secondAt 2000000001]
#guard !(Caption.Panel.checkMandatoryWhere 1000000000 1000000000 [widePanel,longSecond] 1
  (fun r => r.booking == 0) [longRow,secondAt 2000000001])
#guard (Caption.Panel.retimeWhere 1000000000 1000000000 [widePanel,longSecond] 1
  (fun r => r.booking == 0) [longRow,secondAt 2000000001]).isNone

#guard starts [billion,longSecond] [longRow,secondAt 2000000001] ==
  some [(0,0),(1,1000000001)]
#guard starts [longSecond,billion] [longRow,secondAt 2000000002] ==
  some [(0,1),(1,1000000002)]
#guard starts [longSecond,billion] [secondAt 2000000001,longRow] ==
  some [(1,1000000001),(0,0)]
#guard starts [billion,longSecond] [longRow,secondAt 2000000000] == none
#guard starts [widePanel,longSecond] [longRow,secondAt 2000000000] ==
  some [(0,1000000000),(1,1000000000)]

end GamelibTest.CaptionTiming
