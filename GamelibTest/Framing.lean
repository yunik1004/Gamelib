import Gamelib.Space.Occlusion

namespace GamelibTest.Framing
open Gamelib Gamelib.CameraRig

private def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩
private def window : Rect := ⟨5,4,30,22⟩
private def left : Target Nat := ⟨0,⟨41,32,4,4⟩,window⟩
private def right : Target Nat := ⟨1,⟨68,51,3,3⟩,window⟩

#guard (rig.follow (10,20) (20,15)).toOption == some (10,20)
#guard (rig.follow (0,0) (20,15)).toOption == some (10,20)
#guard (rig.follow (72,54) (20,15)).toOption == some (52,39)
#guard (rig.follow (109,79) (20,15)).toOption == some (70,50)
#guard (rig.frame [left,right] (10,20)).toOption == some (36,28)
#guard (rig.frame [right,left] (70,50)).toOption == some (36,28)
#guard (rig.frame [left] (22,23)).toOption == some (22,23)
#guard (rig.camera (36,28)).projection.apply (36,28) == some (0,0)
#guard (rig.camera (36,28)).projection.apply (75,57) == some (39,29)
#guard (rig.camera (36,28)).projection.apply (76,57) == none
#guard (rig.camera (36,28)).projection.apply (35,28) == none
#guard (rig.camera (36,28)).projection.apply (40,58) == none

private def failure (r : CameraRig) (ts : List (Target Nat)) :=
  match r.frame ts (0,0) with
  | .error e => some e
  | .ok _ => none

private def far := {right with world.x := 69}
private def low := {right with world.y := 52}
#guard failure rig [left,far] == some ⟨.horizontal,.target far,.target left⟩
#guard failure rig [left,low] == some ⟨.vertical,.target low,.target left⟩
#guard failure {rig with size := (0,1)} [] == some ⟨.horizontal,.bounds,.bounds⟩
#guard failure {rig with size := (40,61)} [] == some ⟨.vertical,.bounds,.bounds⟩
#guard (failure rig [{left with world.width := 0}]).isSome
#guard (failure rig [{left with window.height := 0}]).isSome
#guard (failure rig [{left with window.x := 11}]).isSome
#guard (failure rig [{left with world.x := 0}]).isSome
#guard (failure rig [{left with world.width := 31}]).isSome
#guard (failure rig [{left with world.width := 41,window := rig.screen}]).isSome
#guard (rig.frame [{left with world.x := 10,window := rig.screen}] (22,24)).toOption ==
  some (10,24)

private def exhaustive (n : Nat) :=
  let r : CameraRig := ⟨⟨1,2,6,5⟩,(3,3)⟩
  let a := (n % 6+1,n / 6 % 5+2)
  let b := (n / 30 % 6+1,n / 180 % 5+2)
  let preferred := (n / 900 % 3 * 3,n / 2700 % 3 * 3)
  let ts : List (Target Nat) :=
    [⟨0,⟨a.1,a.2,1,1⟩,r.screen⟩,⟨1,⟨b.1,b.2,1,1⟩,⟨1,0,2,2⟩⟩]
  let origins := (List.range' 1 4).flatMap fun x => (List.range' 2 3).map (x,·)
  let valid := origins.filter fun p =>
    (r.viewport p).contains a && ((r.camera p).projection.apply b).any (Rect.contains ⟨1,0,2,2⟩)
  (r.frame ts preferred).toOption == valid.minOn? (travel preferred)

example : (List.range 8100).all exhaustive = true := by native_decide

private def board : CameraRig := ⟨⟨0,0,9,9⟩,(5,5)⟩
private def marker : Target Nat := ⟨0,⟨4,4,1,1⟩,board.screen⟩
private def bar : Rect := ⟨2,0,2,5⟩
#guard (board.frameClear [marker] [bar] (2,2)).toOption == some (some (3,2))
#guard (board.frameClear [marker] [bar,bar] (2,2)).toOption == some (some (3,2))
#guard (board.frameClear [marker] [⟨2,0,0,5⟩] (2,2)).toOption == some (some (2,2))
#guard (board.frameClear [marker] [⟨2,0,9,5⟩] (2,2)).toOption == some (some (3,2))
#guard (board.frameClear [marker] [⟨5,0,1,5⟩] (2,2)).toOption == some (some (2,2))
#guard (board.frameClear [marker] [board.screen] (2,2)).toOption == some none
#guard (board.frameClear ([] : List (Target Nat)) [board.screen] (2,2)).toOption ==
  some (some (2,2))
#guard (rig.frameClear [left,far] [rig.screen] (0,0)).toOption == none
#guard (rig.frameClear [left,right] [⟨5,4,1,1⟩] (0,0)).toOption == some none
#guard (rig.frameClear [left,right] [⟨9,4,1,1⟩] (0,0)).toOption == some (some (36,28))

private def large : CameraRig := ⟨⟨0,0,10^15,10^15⟩,(10^9,10^9)⟩
#guard (large.frameClear [⟨0,⟨10^12,10^12,1,1⟩,large.screen⟩]
    [⟨0,0,10^8,10^9⟩] (10^12,10^12)).toOption == some (some (10^12-10^8,10^12))

-- Compare with pixel-by-pixel projection for every mask of a 3 by 3 screen.
private def scanMask (n : Nat) :=
  let r : CameraRig := ⟨⟨1,2,5,5⟩,(3,3)⟩
  let bits := n % 512
  let preferred := (n / 512 % 3 * 2,n / 1536 % 3 * 3)
  let hud := (List.range 9).filterMap fun i =>
    if bits.testBit i then some (Rect.mk (i%3) (i/3) 1 1) else none
  let ts : List (Target Nat) := [⟨0,⟨3,4,2,1⟩,r.screen⟩,⟨1,⟨2,3,1,1⟩,r.screen⟩]
  let origins := (List.range' 1 3).flatMap fun x => (List.range' 2 3).map (x,·)
  let valid := origins.filter fun p =>
    [(3,4),(4,4),(2,3)].all fun world =>
      ((r.camera p).projection.apply world).any fun pt => hud.all fun h => !h.contains pt
  match r.frameClear ts hud preferred with
  | .error _ => false
  | .ok none => valid.isEmpty
  | .ok (some p) => valid.contains p && valid.all fun q => travel p preferred ≤ travel q preferred

example : (List.range (512*9)).all scanMask = true := by native_decide

end GamelibTest.Framing
