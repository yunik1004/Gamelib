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

end GamelibTest.SpatialAudio
