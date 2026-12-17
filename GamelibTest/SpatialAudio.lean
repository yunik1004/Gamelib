import Gamelib.Presentation.SpatialAudio

namespace GamelibTest.SpatialAudio
open Gamelib

private def curve : DistanceGain := {inner := 1, outer := 3}
#guard (DistanceGain.check 0 (1/2)).isSome
#guard (DistanceGain.check (-1) 3).isNone
#guard (DistanceGain.check 1 1).isNone
#guard (DistanceGain.check 2 1).isNone
#guard curve.atSq 1 == 1
#guard curve.atSq 9 == 0
#guard curve.atSq 10 == 0
#guard curve.atSq (9/4) == 27/32

private def clip : Audio Nat String Rat := ⟨42,"ambience",4/5⟩
#guard clip.spatial curve ⟨1,2,3⟩ ⟨1,2,5⟩ == ⟨42,"ambience",1/2⟩

private def scene : Assembly String String Unit :=
  [⟨⟨"map","",()⟩,[⟨"emit","actor"⟩,⟨"hear","actor"⟩]⟩,⟨⟨"actor","",()⟩,[]⟩]
private def path : SpatialAudio String :=
  {curve, source := ["emit"], listener := ["hear"],
   sourcePoint := ⟨1,0,0⟩, listenerPoint := ⟨0,1,0⟩}

-- Both mounts rise one unit. The local offsets leave a relative position
-- of (x,0,z) initially and (y,0,z) at the end.
private def move (x y z : Rat) (_ slot _ : String) : Option JointSlide :=
  if slot == "emit" then some {
    start := {socket := {position := ⟨x-1,1,z⟩}}, socketEnd := ⟨y-1,2,z⟩ }
  else some {start := {socket := {}}, socketEnd := ⟨0,1,0⟩}

-- Contact includes the outer radius. Positive gain excludes it.
private def fixed (x : Rat) := Assembly.slideFrames (move x x 0) 0

#guard scene.contactIssue "map" path.mounts (fixed 3) == none
#guard (path.sample scene "map" (fixed 3)).toOption == some 0
#guard (path.sample scene "map" (fixed (5/2))).toOption == some (11/32)
#guard scene.contactIssue "map" path.mounts (fixed (7/2)) == some (.separated (49/4))
#guard (path.sample scene "map" (fixed (7/2))).toOption == some 0
#guard (path.sample scene "map" (fun _ _ _ => none)).toOption == none

#guard (path.peak scene "map" (move (-2) 4 2)).toOption == some (1/3,5/8)
#guard (path.peak scene "map" (move (-2) 2 0)).toOption == some (1/2,1)
#guard (path.peak scene "map" (move 0 0 3)).toOption == some (0,0)
#guard match path.peak scene "map" (fun _ _ _ => none) with
  | .error (.left (.missingJoint "map" "emit" "actor")) => true
  | _ => false
#guard match path.sample scene "map" (fun _ slot _ =>
    if slot == "emit" then some {socket := {}} else none) with
  | .error (.right (.missingJoint "map" "hear" "actor")) => true
  | _ => false

-- Twelfths contain every zero crossing for these integer endpoints.
private def check (x y z : Rat) : Bool := Id.run do
  let slides := move x y z
  let .ok (u,peak) := path.peak scene "map" slides | return false
  let sample := fun t => (path.sample scene "map" (Assembly.slideFrames slides t)).toOption
  if sample u != some peak then return false
  let mut best : Rat := 0
  for i in [:13] do
    let t := (i : Rat)/12
    let p := x*(1-t)+y*t
    let d := p*p+z*z
    let gain := if d ≤ 1 then 1 else if d ≥ 9 then 0 else (9-d)/8
    if sample t != some gain then return false
    best := max best gain
  return peak == best

example : ([-2,-1,0,1,2].all fun x => [-2,-1,0,1,2].all fun y =>
    [0,1,2,3,4].all (check x y)) = true := by native_decide

private def span (x y z : Rat) (ticks : Nat) (level : Rat) (strict : Bool := false) :=
  (path.gainWindow scene "map" (move x y z) 17 ticks level strict).toOption.map
    (fun out => out.map fun w => (w.start,w.stop))

#guard span 0 4 0 0 1 == some (some (17,18))
#guard span 4 0 0 0 1 == some none
#guard span 3 3 0 12 0 == some (some (17,30))
#guard span 3 3 0 12 0 true == some none
#guard span (-2) 4 2 10 (5/8) == some none
#guard span (-2) 4 2 12 (5/8) == some (some (21,22))
#guard span (-2) 4 2 3000000000 (5/8) == some (some (1000000017,1000000018))
#guard match path.gainWindow scene "map" (fun _ _ _ => none) 0 0 0 with
  | .error (.left (.missingJoint "map" "emit" "actor")) => true
  | _ => false

-- Compare with direct sampling at every tick. The expected stop is the
-- first tick after the last qualifying sample on the playback clock.
private def windows (x y z : Rat) : Bool := Id.run do
  let slides := move x y z
  let mut samples : List (Nat × Rat) := []
  for i in [:13] do
    let .ok v := path.sample scene "map" (Assembly.slideFrames slides ((i : Rat)/12))
      | return false
    samples := (i+17,v)::samples
  for level in [(-1/4 : Rat),0,1/8,1/2,5/8,1,5/4] do
    for strict in [false,true] do
      let hits := samples.filter fun p => if strict then level < p.2 else level ≤ p.2
      let expected := hits.getLast?.bind fun lo => hits.head?.map fun hi => (lo.1,hi.1+1)
      if span x y z 12 level strict != some expected then return false
  return true

example : ([-2,-1,0,1,2].all fun x => [-2,-1,0,1,2].all fun y =>
    [0,1,2,3,4].all (windows x y)) = true := by native_decide

private def cube : AudioBarrier :=
  {bounds := ⟨⟨-1,-1,-1⟩,⟨1,1,1⟩⟩, transmission := 1/2}

private def clipSpan (a b : Vector3) :=
  (cube.bounds.clipSegment a b).map fun s => (s.first,s.last)

#guard clipSpan ⟨0,0,0⟩ ⟨0,0,0⟩ == some (0,1)
#guard clipSpan ⟨3/2,0,0⟩ ⟨3/2,0,0⟩ == none
#guard clipSpan ⟨3/2,0,0⟩ ⟨0,0,0⟩ == some (1/3,1)
#guard clipSpan ⟨-2,0,0⟩ ⟨-1,0,0⟩ == some (1,1)
#guard clipSpan ⟨-2,0,0⟩ ⟨0,2,0⟩ == some (1/2,1/2)
#guard clipSpan ⟨-2,1,0⟩ ⟨2,1,0⟩ == some (1/4,3/4)
#guard (Box3.mk ⟨1,0,0⟩ ⟨0,1,1⟩).clipSegment ⟨0,0,0⟩ ⟨2,0,0⟩ |>.isNone

private def sheet : AudioBarrier :=
  {bounds := ⟨⟨1,-1,-1⟩,⟨1,2,1⟩⟩, transmission := 2/3}
private def checkPose (world : Rigid3) (walls : List AudioBarrier) :=
  (path.through scene "map" (Assembly.slideFrames (move 2 2 0) 0) world walls).toOption

#guard checkPose {} [] == some (5/8)
#guard checkPose {} [sheet] == some (5/12)
#guard checkPose {} [sheet,sheet] == some (5/18)
#guard
  let clear := {sheet with transmission := 1,range := by decide}
  checkPose {} (sheet :: List.replicate 50000 clear ++ [sheet]) == some (5/18)
#guard checkPose {position := ⟨5,0,0⟩} [sheet] == some (5/8)
#guard checkPose {rotation := {q := ⟨1,0,1,0⟩}} [sheet] == some (5/8)
#guard checkPose {} [{sheet with transmission := 0,range := by decide}] == some 0
#guard match path.through scene "map" (fun _ _ _ => none) {} [cube] with
  | .error (.left (.missingJoint "map" "emit" "actor")) => true
  | _ => false

-- All face crossings for these endpoints occur at multiples of 1/4.
private def points : List Vector3 :=
  [-2,0,2].flatMap fun x => [-2,0,2].flatMap fun y => [-2,0,2].map fun z => ⟨x,y,z⟩

private def checkSegment (a b : Vector3) : Bool :=
  let inBox := fun (v : Rat) => -1 ≤ v && v ≤ 1
  let hits := ([0,1/4,1/2,3/4,1] : List Rat).filter fun t =>
    let p := a.lerp b t
    inBox p.x && inBox p.y && inBox p.z
  clipSpan a b == (hits.head?.bind fun lo => hits.getLast?.map (lo,·))

example : (points.all fun a => points.all (checkSegment a)) = true := by native_decide

private def pan : StereoPan := {width := 4}
#guard pan.splitGain 0 1 == ⟨1/2,1/2⟩
#guard pan.splitGain 4 (3/5) == ⟨0,3/5⟩
#guard pan.splitGain (-5) (3/5) == ⟨3/5,0⟩
#guard pan.atPoint ⟨1,0,0⟩ {} ⟨3,0,0⟩ 1 == ⟨3/4,1/4⟩
#guard (path.stereo scene "map" (Assembly.slideFrames (move 2 2 0) 0) {} [sheet] pan).toOption
  == some ⟨5/48,5/16⟩
#guard match path.stereo scene "map" (fun _ _ _ => none) {} [] pan with
  | .error (.left (.missingJoint "map" "emit" "actor")) => true
  | _ => false

private def poses : List Rigid3 :=
  [{},{position := ⟨-3,1/2,2⟩},{rotation := {q := ⟨1,1,0,0⟩}},
   {position := ⟨1,2,3⟩,rotation := {q := ⟨1,2,3,4⟩}}]

-- For successive quarter turns about Y, the listener's right axis is
-- +X, -Z, -X, +Z. A shared world transform leaves the split unchanged.
private def checkPan (v : Vector3) (world : Rigid3) (p : StereoPan) : Bool := Id.run do
  let turns : List (Rotation3 × Rat) :=
    [(.identity,v.x),({q := ⟨1,0,1,0⟩},-v.z),({q := ⟨0,0,1,0⟩},-v.x),
     ({q := ⟨1,0,-1,0⟩},v.z)]
  for (turn,x) in turns do
    let frames := fun (_ slot _ : String) =>
      if slot == "emit" then some ({socket := {position := ⟨v.x-1,v.y+1,v.z⟩}} : Joint3)
      else some {socket := {rotation := turn}}
    let gain := curve.atSq v.normSq
    let right := if x ≥ p.width then gain else if x ≤ -p.width then 0
      else gain/2 + gain*x/(2*p.width)
    if (path.stereo scene "map" frames world [] p).toOption != some ⟨gain-right,right⟩ then
      return false
  return true

example : (points.all fun v => poses.all fun world =>
    [{width := 1},{width := 2},pan].all (checkPan v world)) = true := by native_decide

private def travel : SoundTravel := {speed := 1/2,halfSpan := 1/2}
#guard travel.delay ⟨0,0,0⟩ == 0
#guard travel.delay ⟨3,4,0⟩ == 10
#guard travel.delay ⟨3,4,1/100⟩ == 11
#guard travel.delay ⟨3/2,2,0⟩ == 5
#guard travel.delay ⟨10^50,0,0⟩ == 2*10^50
#guard travel.arrivals ⟨-1/2,0,0⟩ 10 == ⟨10,12⟩
#guard travel.arrivals ⟨0,1,0⟩ 10 == ⟨13,13⟩

private def heard (turn : Rotation3) (pose : Rigid3) :=
  let frames := fun (_ slot _ : String) =>
    if slot == "emit" then some ({socket := {position := ⟨1,1,0⟩}} : Joint3)
    else some {socket := {rotation := turn}}
  (path.arrivals scene "map" frames pose travel 20).toOption

#guard poses.all fun pose => heard .identity pose == some ⟨25,23⟩ &&
  heard {q := ⟨0,0,1,0⟩} pose == some ⟨23,25⟩
#guard match path.arrivals scene "map" (fun _ _ _ => none) {} travel 0 with
  | .error (.left (.missingJoint "map" "emit" "actor")) => true
  | _ => false
#guard (path.arrivals scene "map" (Assembly.slideFrames (move 10 10 0) 0) {} travel 0).toOption
  == some ⟨21,19⟩

-- Scan elapsed ticks for each ear independently. All offsets are within
-- five units and the smallest speed is one quarter unit per tick.
private def checkTravel (s : SoundTravel) (x y z : Rat) : Bool :=
  let first := fun (ear : Rat) => (List.range 21).find? fun (tick : Nat) =>
    let radius := (tick : Rat)*s.speed
    (x-ear)*(x-ear) + y*y + z*z ≤ radius*radius
  let times := s.arrivals ⟨x,y,z⟩ 37
  (first (-s.halfSpan)).map (37+·) == some times.left &&
    (first s.halfSpan).map (37+·) == some times.right

private def coordinates : List Rat := [-2,-1/2,0,1/2,2]
example : ([({speed := 1/4} : SoundTravel),travel,{speed := 1,halfSpan := 1},
    {speed := 5/3,halfSpan := 1/3}].all fun s => coordinates.all fun x =>
    coordinates.all fun y => coordinates.all (checkTravel s x y)) = true := by native_decide

private def pulse : SoundTravel := {speed := 1,halfSpan := 1/2}
#guard pulse.movingDelay ⟨1,0,0⟩ ⟨3,0,0⟩ 1 == some (1,3/8)
#guard pulse.movingDelay ⟨1,0,0⟩ ⟨-1,0,0⟩ 100 == none
#guard pulse.movingDelay ⟨2,0,0⟩ ⟨1,0,0⟩ 1 == some (1,1)
#guard pulse.movingDelay ⟨2,0,0⟩ ⟨-1/2,0,0⟩ 3 == none
#guard pulse.movingDelay ⟨2,0,0⟩ ⟨-1/2,0,0⟩ 4 == some (4,4)
#guard pulse.movingDelay ⟨10^40,0,0⟩ ⟨-1/2,0,0⟩ (10^41) == some (2*10^40,(2 : Rat)*10^40)
#guard pulse.movingArrivals ⟨1,0,0⟩ ⟨0,0,0⟩ 20 1 == (none,some 21)
#guard (SoundTravel.mk 4 0 (by decide) (by decide)).movingDelay
  ⟨3,4,0⟩ ⟨5,0,0⟩ 2 == some (2,5/3)

private def moving (world : Rigid3) (v : Vector3) :=
  (path.movingArrivals scene "map" (Assembly.slideFrames (move 2 2 0) 0)
    world travel v 20 10).toOption

#guard moving {} ⟨1/2,0,0⟩ == some (some 23,some 22)
#guard moving {rotation := {q := ⟨0,0,1,0⟩}} ⟨1/2,0,0⟩ == some (none,none)
#guard moving {rotation := {q := ⟨0,0,1,0⟩}} ⟨-1/2,0,0⟩ == some (some 23,some 22)

-- In one dimension, first contact occurs at separation divided by
-- closing speed, even if the listener later outruns the wave.
private def checkMoving (x v : Rat) (cap : Nat) : Bool := Id.run do
  let closing := if x < 0 then 1-v else 1+v
  let expected := if x == 0 then some 0 else if closing ≤ 0 then none else
    let entry := ((if x < 0 then -x else x)/closing).ceil.toNat
    if entry ≤ cap then some entry else none
  let result := pulse.movingDelay ⟨x,0,0⟩ ⟨v,0,0⟩ cap
  if result.map Prod.fst != expected then return false
  let some (n,t) := result | return true
  return 0 ≤ t && t ≤ n && -t ≤ x-v*t && x-v*t ≤ t

example : (coordinates.all fun x => [-3,-1,-1/2,0,1/2,1,3].all fun v =>
    (List.range 6).all (checkMoving x v)) = true := by native_decide

private inductive Band where
  | bass
  | treble

private def room : Acoustics Band :=
  { curve, travel := pulse, barriers := fun
    | .bass => [sheet]
    | .treble => [{sheet with transmission := 1/5, range := by decide +kernel}] }

private def mic : Vector3 := ⟨0,0,0⟩
private def bounce : Vector3 := ⟨2,0,0⟩

-- The sheet passes more bass. Neither band changes the propagation delay.
#guard room.direct .bass mic bounce == ⟨2,5/12,by decide +kernel⟩
#guard room.direct .treble mic bounce == ⟨2,1/8,by decide +kernel⟩
#guard (room.direct .treble mic mic).gain == 1
#guard (room.direct .bass mic ⟨3,0,0⟩).gain == 0
#guard (room.direct .treble mic ⟨0,2,0⟩).gain == 5/8

-- Both legs cross the sheet. Each retains 5/12 before the reflection loss.
#guard room.reflected .bass mic bounce mic (1/2) == some ⟨4,25/288,by decide +kernel⟩
-- A bounce on the sheet touches its closed boundary on both legs.
#guard room.reflected .bass mic ⟨1,0,0⟩ mic (1/2) == some ⟨2,2/9,by decide +kernel⟩
#guard room.reflected .treble mic bounce mic 1 == some ⟨4,1/64,by decide +kernel⟩
#guard room.reflected .bass mic bounce mic 0 == some ⟨4,0,by decide⟩
#guard (room.reflected .bass mic bounce mic (-1/4)).isNone
#guard (room.reflected .bass mic bounce mic (5/4)).isNone
#guard room.reflected .bass mic ⟨1/4,0,0⟩ mic 1 == some ⟨2,1,by decide⟩

private def tailOf (spacing : Nat) (feedback : Rat) (count : Nat) :=
  ((room.direct .treble mic bounce).reverb spacing feedback count).map
    (List.map fun tap => (tap.delay,tap.gain))

#guard tailOf 3 (1/2) 3 == some [(5,1/16),(8,1/32),(11,1/64)]
#guard tailOf 2 0 2 == some [(4,0),(6,0)]
#guard tailOf 1 (1/2) 0 == some []
#guard tailOf 0 (1/2) 0 == none
#guard tailOf 3 (-1/2) 1 == none
#guard tailOf 3 1 1 == none

end GamelibTest.SpatialAudio
