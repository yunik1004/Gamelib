import Gamelib.Interaction.BeamFocus

namespace GamelibTest.BeamFocus
open Gamelib Gamelib.Analog

private def axis : Heading → Int × Int
  | .east => (1,0)
  | .west => (-1,0)
  | .north => (0,-1)
  | .south => (0,1)
  | .northEast => (1,-1)
  | .northWest => (-1,-1)
  | .southEast => (1,1)
  | .southWest => (-1,1)

-- Project all four corners directly in screen coordinates.
private def span (r : Rect) (dx dy : Int) : Int × Int :=
  let corners := [(r.x,r.y),(r.x+r.width,r.y),(r.x,r.y+r.height),(r.x+r.width,r.y+r.height)]
  let values := corners.map fun (x,y) => (x : Int)*dx + (y : Int)*dy
  (values.min?.getD 0,values.max?.getD 0)

private def compareCorners (src dst : Rect) (d : Heading) : Bool :=
  let (dx,dy) := axis d
  let gap := (span dst dx dy).1 - (span src dx dy).2
  let (a,b) := span src (-dy) dx
  let (c,e) := span dst (-dy) dx
  let inside := src.width > 0 && src.height > 0 && dst.width > 0 && dst.height > 0 &&
    gap ≥ 0 && max a c < min b e
  d.inBeam src dst == inside && d.beamGap src dst == 2 * gap.toNat

private def shapes : List (Nat × Nat) := [(0,2),(2,0),(1,1),(3,2),(2,4)]
#guard shapes.all fun (w,h) => shapes.all fun (u,v) =>
  (List.range 9).all fun x => (List.range 9).all fun y =>
    Heading.compass.all (compareCorners ⟨4,4,w,h⟩ ⟨x,y,u,v⟩)

private def src : Rect := ⟨4,4,4,4⟩
#guard Heading.east.inBeam src ⟨8,7,3,1⟩
#guard !(Heading.east.inBeam src ⟨8,8,3,1⟩)
#guard !(Heading.east.inBeam src ⟨7,4,30,4⟩)
#guard Heading.southEast.inBeam src ⟨8,8,1,1⟩
#guard Heading.southEast.beamGap src ⟨9,10,1,1⟩ == 6

private def tile (i : Nat) (r : Rect) : Widget Nat Bool Unit Nat where
  id := i
  frame := r
  handle _ _ := some i
  enabled on := i != 1 || on
  visible on := i != 2 || on

private def board (ws : List (Widget Nat Bool Unit Nat)) : Panel Nat Bool Unit Nat :=
  ⟨⟨0,0,64,64⟩,tile 0 src :: ws⟩

private def east (ws : List (Widget Nat Bool Unit Nat)) :=
  ((board ws).beamTarget (fun _ _ => true) true src .east).map Prod.fst

-- An edge can be closer even when the center is farther away.
#guard east [tile 1 ⟨9,4,1,4⟩,tile 2 ⟨8,4,40,4⟩] == some 2
#guard east [tile 1 ⟨8,4,40,4⟩,tile 2 ⟨8,4,1,4⟩] == some 2
#guard east [tile 2 ⟨8,3,4,4⟩,tile 1 ⟨8,5,4,4⟩] == some 2
#guard east [tile 1 ⟨8,5,4,4⟩,tile 2 ⟨8,3,4,4⟩] == some 1
#guard east [tile 1 ⟨8,8,4,4⟩,tile 2 ⟨7,4,4,4⟩] == none

-- Skip a larger gap and then a farther center at the same gap. The two
-- remaining candidates tie on both scores while the nearest tile is disabled.
private def tiedTarget (on : Bool) (a b : Widget Nat Bool Unit Nat) :=
  let panel := board [tile 6 ⟨16,4,1,4⟩,tile 5 ⟨10,4,12,4⟩,tile 1 ⟨8,4,4,4⟩,a,b]
  panel.beamTarget (fun _ _ => true) on src .east

#guard tiedTarget false (tile 4 ⟨10,3,4,4⟩) (tile 3 ⟨10,5,4,4⟩) == some (4,⟨10,3,4,4⟩)
#guard tiedTarget false (tile 3 ⟨10,5,4,4⟩) (tile 4 ⟨10,3,4,4⟩) == some (3,⟨10,5,4,4⟩)
#guard tiedTarget true (tile 4 ⟨10,3,4,4⟩) (tile 3 ⟨10,5,4,4⟩) == some (1,⟨8,4,4,4⟩)

private def menu := board [
  tile 1 ⟨8,4,4,4⟩,tile 2 ⟨12,4,4,4⟩,tile 3 ⟨16,4,4,4⟩,tile 4 ⟨20,4,4,4⟩,
  tile 5 ⟨24,8,4,4⟩]
private def scope (_ : Bool) (i : Nat) := i != 3
private def keys : List (String × Heading) := [("next",.east),("back",.west)]
private def plan := menu.beamPlan scope keys fun _ i _ => some i
private def game : System Bool Nat Nat := ⟨false,fun _ i => some ⟨true,[i]⟩⟩

#guard (menu.beamMoves scope false keys).step 0 "next" == some 4
#guard (plan.moves false).step 1 "next" == none
#guard (plan.moves false).step 2 "next" == none
#guard (plan.moves true).step 3 "next" == none
#guard (plan.moves true).step 0 "next" == some 1
#guard (plan.moves true).step 4 "next" == none

-- The second press has no target, so it activates widget 4. Activation
-- reveals widget 2, which becomes the next destination on the way back.
#guard match menu.controller game plan 0 with
  | .error _ => false
  | .ok ui => match ui.runFrom ui.initial ["next","next","back"] with
    | none => false
    | some out => out.state == (true,2) && out.signals == [4]

private def reset := menu.beamPlan scope keys (fun _ i _ => some i) (fun _ _ _ _ => 0)
#guard match menu.controller game reset 0 with
  | .error _ => false
  | .ok ui => match ui.runFrom ui.initial ["next","next","next"] with
    | none => false
    | some out => out.state == (true,1) && out.signals == [4]

end GamelibTest.BeamFocus
