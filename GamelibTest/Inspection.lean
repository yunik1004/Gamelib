import Gamelib.Verification.Inspection
import Gamelib.Verification.Inspection.Conflict
import Gamelib.Verification.Inspection.Markers
import Gamelib.Verification.Inspection.Placement
import Gamelib.Verification.Rig

namespace GamelibTest.Inspection
open Gamelib

private def red : RGB := ⟨255, 0, 0⟩
private def image : ImageFacts := ⟨4, 4, 4, 3, some ⟨1, 1, 2, 2⟩, some red, 3⟩
#guard (ImageFacts.transparentMargin 1).test image
#guard !(ImageFacts.transparentMargin 2).test image
#guard !(ImageFacts.transparentMargin 1).test {image with ink := some ⟨1,1,0,2⟩}
#guard !(ImageFacts.transparentMargin 1).test {image with visible := 0}
#guard (ImageFacts.color red 0 3).test image
#guard !(ImageFacts.color red 0 3).test {image with opaqueCount := 2}
#guard !(ImageFacts.color red 0 3).test {image with visible := 17}

private def transparent : ImageFacts := ⟨4, 4, 0, 0, none, none, 0⟩
#guard transparent.consistent && !(ImageFacts.transparentMargin 0).test transparent
#guard ImageFacts.consistent {transparent with visible := 1, ink := some ⟨0,0,1,1⟩}
#guard !ImageFacts.consistent {transparent with visible := 1, ink := some ⟨0,0,2,2⟩}
#guard !ImageFacts.consistent {image with ink := some ⟨3,3,2,2⟩}
#guard !ImageFacts.consistent {image with dominant := none}
#guard !ImageFacts.consistent {image with dominantCount := 0}
#guard (ImageFacts.color ⟨254,1,0⟩ 1 3).test image
#guard !(ImageFacts.color ⟨254,1,0⟩ 0 3).test image

-- A 4096 × 4096 image can use each byte RGB value once. One more
-- opaque pixel forces a repeated color, even with a larger canvas.
private def largeImage (opaquePixels peak : Nat) : ImageFacts :=
  ⟨4099,4098,opaquePixels,opaquePixels,some ⟨1,1,4097,4096⟩,some red,peak⟩

#guard (largeImage (2^24) 1).consistent
#guard !(largeImage (2^24+1) 1).consistent
#guard !(ImageFacts.color red 0 1).test (largeImage (2^24+1) 1)
#guard !(ImageFacts.transparentMargin 1).test (largeImage (2^24+1) 1)
#guard (ImageFacts.dimensions 4099 4098).test (largeImage (2^24+1) 1)
#guard (largeImage (2^24+1) 2).consistent
#guard (largeImage (2^24*3) 3).colorCountsFit
#guard !(largeImage (2^24*3+1) 3).colorCountsFit
#guard {image with opaqueCount := 2^24, dominantCount := 1}.colorCountsFit

private def bounds : Box3 := ⟨⟨0,0,0⟩, ⟨1,1,0⟩⟩
private def mesh : MeshFacts :=
  ⟨4, [⟨"a","surface",some red,bounds,1⟩, ⟨"b","surface",none,bounds,1⟩]⟩
#guard (MeshFacts.fits bounds).test mesh
#guard !(MeshFacts.fits bounds).test ⟨0,[]⟩
#guard (MeshFacts.budget 4 2).test mesh && !(MeshFacts.budget 4 1).test mesh
#guard
  let large : MeshFacts := ⟨4,List.replicate 100000 ⟨"a","surface",none,bounds,2⟩⟩
  (MeshFacts.budget 4 200000).test large && !(MeshFacts.budget 4 199999).test large
#guard !(MeshFacts.materialColor "surface" red 0).test mesh
#guard (MeshFacts.component "a" "surface").test mesh

private def root : Bone := ⟨"root", none⟩
private def child : Bone := ⟨"child", some "root"⟩
private def rig : RigFacts := ⟨3, 1, 0, [child, root], []⟩
#guard RigFacts.skin.test rig
#guard !RigFacts.skin.test {rig with invalidWeights := 1}
#guard !RigFacts.skin.test {rig with bones := [child]}
#guard !RigFacts.skin.test {rig with bones := [root, root]}
#guard !RigFacts.skin.test {rig with bones := [child, ⟨"root", some "child"⟩]}

private def motion (times : List Nat) (varying := true) : Bool :=
  let track : KeyTrack := ⟨"child", "rotation", times, varying⟩
  let clip : MotionClip := ⟨"move", 100, [track]⟩
  (RigFacts.motion "move" "child" "rotation" times).test {rig with clips := [clip]}

#guard motion [0, 50, 100]
#guard motion [0, 0, 100]
#guard !motion [0, 100] false
#guard !motion []
#guard !motion [0]
#guard !motion [50, 0]
#guard !motion [0, 101]
#guard motion (List.replicate 100000 100)
#guard !motion (List.replicate 99999 100 ++ [99])

private def clip : MarkerFacts String :=
  ⟨{origin := -1/3, rate := 3/2}, 3,
    [⟨2,"impact"⟩,⟨0,"start"⟩,⟨3,"end"⟩,⟨1,"echo"⟩,⟨3,"echo"⟩,⟨3,"echo"⟩]⟩

private def audio : MarkerFacts Nat :=
  ⟨{origin := 1/8, rate := 4}, 5, [⟨3,1⟩,⟨4,2⟩,⟨6,3⟩]⟩

#guard (clip.time "start").toOption == some (-1/3)
#guard (clip.time "impact").toOption == some 1
#guard match clip.time "silent" with
  | .error .missing => true
  | _ => false
#guard match clip.time "end" with
  | .error (.outside 3 3) => true
  | _ => false
#guard match ({clip with duration := 0}).time "start" with
  | .error (.outside 0 0) => true
  | _ => false
#guard match clip.time "echo" with
  | .error (.ambiguous 3) => true
  | _ => false

#guard (MarkerFacts.lag "impact" 1 clip audio).toOption == some (-1/8)
#guard (MarkerFacts.lag 1 "impact" audio clip).toOption == some (1/8)
#guard match MarkerFacts.lag "echo" 3 clip audio with
  | .error (.source (.ambiguous 3)) => true
  | _ => false
#guard match MarkerFacts.lag "impact" 3 clip audio with
  | .error (.target (.outside 6 5)) => true
  | _ => false

private def inSync (event : String) (sound : Nat) :=
  (MarkerFacts.lagWithin "sync" event sound ⟨-1/8,1/8,by decide +kernel⟩).test (clip,audio)

#guard inSync "impact" 1 && inSync "impact" 2
#guard !inSync "start" 1 && !inSync "impact" 3 && !inSync "impact" 4
#guard !inSync "silent" 1 && !inSync "echo" 2 && !inSync "end" 2

private def tolerance : Interval Rat := ⟨-1/8,1/8,by decide +kernel⟩
private def silent : MarkerFacts Nat := {audio with markers := []}
private def noTicks : MarkerFacts Nat := {audio with duration := 0}

#guard match MarkerFacts.targetTicks "impact" tolerance clip silent with
  | .ok (some span) => span.first == 3 && span.last == 4
  | _ => false
#guard match MarkerFacts.targetTicks 1 ⟨1/8,1/8,by decide +kernel⟩ audio clip with
  | .ok (some span) => span.first == 2 && span.last == 2
  | _ => false
#guard match MarkerFacts.targetTicks "impact" ⟨-1,1,by decide +kernel⟩ clip audio with
  | .ok (some span) => span.first == 0 && span.last == 4
  | _ => false
#guard match MarkerFacts.targetTicks "start" tolerance clip audio with
  | .ok none => true
  | _ => false
#guard match MarkerFacts.targetTicks "impact" ⟨-1/9,1/9,by decide +kernel⟩ clip audio with
  | .ok none => true
  | _ => false
#guard match MarkerFacts.targetTicks "impact" tolerance clip noTicks with
  | .ok none => true
  | _ => false
#guard match MarkerFacts.targetTicks "echo" tolerance clip noTicks with
  | .error (.ambiguous 3) => true
  | _ => false
#guard match MarkerFacts.closestTick "silent" tolerance clip noTicks 0 with
  | .error .missing => true
  | _ => false
#guard match MarkerFacts.closestTick "end" tolerance clip audio 4 with
  | .error (.outside 3 3) => true
  | _ => false

#guard [(0,3),(3,3),(4,4),(5,4),(10^30,4)].all fun (tick,expected) =>
  (MarkerFacts.closestTick "impact" tolerance clip silent tick).toOption == some (some expected)
#guard (MarkerFacts.closestTick "start" tolerance clip audio 0).toOption == some none

open MarkerFacts

private def light : MarkerFacts Bool := ⟨{origin := 0, rate := 8},10,[]⟩
private def impact := constraintFor "impact" tolerance clip
private def lead := constraintFor 1 ⟨-1/4,0,by decide +kernel⟩ audio
private def early := constraintFor 1 ⟨-1/4,-1/8,by decide +kernel⟩ audio

-- Impact permits ticks 7–9 and the audio lead permits 5–7 on the light track.
#guard match commonTicks [impact,lead] light with
  | .ok (some span) => span.first == 7 && span.last == 7
  | _ => false
#guard (closestCommonTick [lead,impact] light 0).toOption == some (some 7)
#guard (closestCommonTick [impact,lead] light 100).toOption == some (some 7)
#guard (closestCommonTick [impact,early] light 7).toOption == some none
#guard match commonTicks [] light with
  | .ok (some span) => span.first == 0 && span.last == 9
  | _ => false
#guard (closestCommonTick [] light 6).toOption == some (some 6)
#guard (closestCommonTick [] light 10).toOption == some (some 9)
#guard (closestCommonTick [] noTicks 0).toOption == some none

-- A disjoint pair still requires checking later sources in input order.
private def invalid := [impact,early,constraintFor "echo" tolerance clip,constraintFor 3 tolerance audio]
#guard match commonTicks invalid light with
  | .error (2,.ambiguous 3) => true
  | _ => false
#guard match closestCommonTick invalid noTicks 5 with
  | .error (2,.ambiguous 3) => true
  | _ => false
#guard match commonTicks invalid.reverse light with
  | .error (0,.outside 6 5) => true
  | _ => false

private def beforeStart := constraintFor "start" tolerance clip
private def onImpact := constraintFor "impact" ⟨0,0,by decide +kernel⟩ clip

#guard match placementConflict [] light, placementConflict [lead,impact] light with
  | .ok none, .ok none => true
  | _, _ => false
#guard match placementConflict [] noTicks, placementConflict [impact] noTicks with
  | .ok (some .emptyClip), .ok (some .emptyClip) => true
  | _, _ => false
-- Tick 8 on the light grid lies between audio ticks 3 and 4.
#guard match placementConflict [impact,onImpact,beforeStart] audio with
  | .ok (some (.single 1)) => true
  | _ => false
#guard match placementConflict [impact,early,beforeStart,beforeStart] light with
  | .ok (some (.single 2)) => true
  | _ => false
-- The first highest lower bound wins, followed by the first window ending before it.
#guard match placementConflict [lead,early,impact,impact,early] light with
  | .ok (some (.pair 2 1)) => true
  | _ => false
#guard match placementConflict [impact,lead,onImpact,onImpact,early] light with
  | .ok (some (.pair 2 1)) => true
  | _ => false
#guard match placementConflict [impact,lead,early] light with
  | .ok (some (.pair 0 2)) => true
  | _ => false
#guard match placementConflict invalid noTicks, placementConflict (beforeStart :: invalid) light with
  | .error (2,.ambiguous 3), .error (3,.ambiguous 3) => true
  | _, _ => false

end GamelibTest.Inspection
