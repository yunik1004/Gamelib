import Gamelib.Space.Navigation
import Gamelib.Space.Passage

open Gamelib
namespace PassageTest

def door : FloorPlan := ⟨⟨0,0,5,3⟩,[⟨2,0,1,1⟩,⟨2,2,1,1⟩]⟩
#guard door.route (1,1) (0,1) (4,1) GridMove.unitSteps 3 == .cutoff
#guard door.route (1,1) (0,1) (4,1) GridMove.unitSteps 4 == .found (List.replicate 4 (.east 1))
#guard door.route (1,2) (0,1) (4,1) GridMove.unitSteps 9 == .unreachable
#guard door.route (1,1) (0,1) (4,1) [.east 1,.east 4] 1 == .found [.east 4]
#guard door.route (1,1) (0,0) (4,0) [.east 4] 1 == .unreachable
#guard door.route (1,1) (0,0) (4,0) GridMove.unitSteps 6 ==
  .found [.east 1,.south 1,.east 1,.east 1,.east 1,.north 1]
#guard door.follow (2,1) (0,1) [.east 3,.west 3] == some (0,1)
#guard door.follow (1,1) (1,1) [.west 2] == none
#guard door.follow (1,1) (1,1) [.north 2] == none
#guard door.follow (0,1) (0,1) [.east 4] == none
#guard door.follow (1,0) (0,0) [.south 2] == none
#guard door.follow (1,1) (0,0) [.east 0] == some (0,0)
#guard door.route (1,1) (2,0) (2,0) GridMove.unitSteps 1 == .unreachable
#guard door.route (1,1) (0,0) (2,0) GridMove.unitSteps 0 == .unreachable
#guard door.route (1,1) (2,1) (2,1) GridMove.unitSteps 0 == .found []
#guard door.route (1,1) (1,1) (2,1) [] 0 == .unreachable

def offset : FloorPlan := ⟨⟨10,20,4,6⟩,[⟨10,22,2,1⟩]⟩
#guard offset.follow (2,2) (12,24) [.north 4,.west 2] == some (10,20)
#guard offset.follow (2,2) (10,24) [.north 4] == none
#guard offset.follow (2,2) (10,20) [.west 1] == none

-- Build a separate graph by enumerating occupied cells and adjacent anchors.
private def cells : List Point2 := (List.range 9).map fun n => (n%3,n/3)

private def check (mask : Nat) (size : Point2) : Bool :=
  let blocked := cells.filter fun p => mask.testBit (p.1+3*p.2)
  let plan : FloorPlan := ⟨⟨0,0,3,3⟩,blocked.map (fun p => ⟨p.1,p.2,1,1⟩)⟩
  let anchors := cells.filter fun p =>
    (List.range size.1).all fun x => (List.range size.2).all fun y =>
      let c := (p.1+x,p.2+y)
      cells.contains c && !blocked.contains c
  let g : Network Point2 := ⟨fun p => anchors.filter fun q =>
    (p.1-q.1) + (q.1-p.1) + (p.2-q.2) + (q.2-p.2) == 1⟩
  let target := (3-size.1,3-size.2)
  let d := if anchors.contains (0,0) then g.distance (0,0) target 9 else none
  match plan.route size (0,0) target GridMove.unitSteps 9 with
  | .found path => d == some path.length && plan.follow size (0,0) path == some target
  | .unreachable => d.isNone
  | _ => false

#guard (List.range 512).all fun mask => [(1,1),(1,2),(2,1),(2,2)].all (check mask)

-- Compare a long move with repeated unit moves, including zero and overshoot.
private def strideCells := (List.range 16).map fun i => (i%4,i/4)
private def checkStride (wall : Point2) (size start : Point2) : Bool :=
  let plan : FloorPlan := ⟨⟨0,0,4,4⟩,[⟨wall.1,wall.2,1,1⟩]⟩
  (List.range 6).all fun n =>
    [GridMove.east,GridMove.west,GridMove.south,GridMove.north].all fun dir =>
      plan.advance size start (dir n) ==
        plan.follow size start (List.replicate n (dir 1))

#guard strideCells.all fun wall => strideCells.all fun start =>
  [(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)].all fun size => checkStride wall size start

end PassageTest
