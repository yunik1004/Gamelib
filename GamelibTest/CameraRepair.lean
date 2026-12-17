import Gamelib.Space.Occlusion

namespace GamelibTest.CameraRepair
open Gamelib Gamelib.CameraRig

private def stage : CameraRig := ⟨⟨0,0,6,3⟩,(4,3)⟩
private def exit : Target Nat := ⟨0,⟨3,1,1,1⟩,stage.screen⟩
private def left : Rect := ⟨0,0,2,3⟩
private def right : Rect := ⟨2,0,2,3⟩
private def popup : Rect := ⟨2,1,3,1⟩

#guard (stage.frameClear [exit] [left,right,popup] (0,0)).toOption == some none
#guard (stage.frameRepair [exit] [left,right,popup] (0,0)).toOption == some ((2,0),[0])
#guard (stage.frameRepair [exit] [left,right] (1,0)).toOption == some ((1,0),[1])
#guard (stage.frameRepair [exit] [right] (0,0)).toOption == some ((2,0),[])
#guard (stage.frameRepair [exit] [stage.screen,stage.screen] (1,0)).toOption ==
  some ((1,0),[0,1])
#guard blockedOverlays [exit,exit] [left,right,popup] (1,0) == [1,2]
#guard (stage.frameRepair [exit,{exit with world.x := 6}] [left] (0,0)).toOption == none

-- Moving one cell on a large map leaves the exit at the right edge of the panel.
private def far : CameraRig := ⟨⟨0,0,10^30,10^30⟩,(4,3)⟩
private def distant : Target Nat := ⟨0,⟨10^20+1,10^20+1,1,1⟩,far.screen⟩
#guard (far.frameRepair [distant] [left] (10^20,10^20)).toOption ==
  some ((10^20-1,10^20),[])

-- Every panel misses the nearest origin. No edge combinations are needed.
private def wide : CameraRig := ⟨⟨0,0,10000,10000⟩,(5000,5000)⟩
private def pin : Target Nat := ⟨0,⟨4000,4000,1,1⟩,wide.screen⟩
private def diagonal : List Rect := (List.range' 1 4000).map fun i => ⟨i,i,1,1⟩
#guard (wide.frameRepair [pin] diagonal (4000,4000)).toOption == some ((4000,4000),[])

-- Enumerate every map origin and check each panel against the subjects directly.
private def board : CameraRig := ⟨⟨1,1,7,5⟩,(4,3)⟩
private def positions := (List.range' 1 4).flatMap fun x => (List.range' 1 3).map (x,·)
private def hud : List Rect := [left,right,popup,⟨1,1,1,1⟩,⟨1,0,0,3⟩,left]

private def compare (subjects : List (Target Nat)) (panels : List Rect) (preferred : Point2) :=
  let feasible := positions.filter fun p => subjects.all fun s =>
    board.screen.fits s.window && (atOrigin p s.window).fits s.world
  let hide := fun p => panels.zipIdx.filterMap fun (r,i) =>
    if subjects.any (fun s => s.world.overlaps (atOrigin p r)) then some i else none
  match board.frameRepair subjects panels preferred with
  | .error _ => feasible.isEmpty
  | .ok (p,ids) => feasible.contains p && ids == hide p && feasible.all fun q =>
      ids.length < (hide q).length ||
        (ids.length == (hide q).length && travel p preferred ≤ travel q preferred)

private def scenes : List (List (Target Nat)) :=
  let player : Target Nat := ⟨1,⟨4,3,2,1⟩,board.screen⟩
  [[],[exit],[player],[player,exit],[{player with window := ⟨1,0,3,2⟩}],
    [player,{exit with world.x := 1}]]

#guard scenes.all fun subjects => (List.range 64).all fun mask =>
  let panels := hud.zipIdx.filterMap fun (r,i) => if mask.testBit i then some r else none
  [(0,0),(1,3),(2,2),(3,1),(4,2),(9,9)].all (compare subjects panels)

end GamelibTest.CameraRepair
