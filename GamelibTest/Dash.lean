import Gamelib.Space.Passage.Dash

namespace GamelibTest.Dash
open Gamelib

private def hall : FloorPlan := ⟨⟨2,3,12,8⟩,[⟨8,5,1,3⟩]⟩

-- The far endpoint is free but a thin wall blocks the sweep.
#guard hall.fits (2,1) (11,5)
#guard hall.advance (2,1) (2,5) (.east 9) == none
#guard hall.dash (2,1) (2,5) (.east 9) == some ((6,5),4)
#guard hall.dash (2,1) (6,5) (.east 9) == some ((6,5),0)
#guard hall.dash (2,1) (2,4) (.east 9) == some ((11,4),9)
#guard hall.dash (2,2) (2,4) (.east 9) == some ((6,4),4)
#guard hall.dash (1,1) (12,5) (.west 20) == some ((9,5),3)
#guard hall.dash (1,1) (8,10) (.north 20) == some ((8,8),2)
#guard hall.dash (1,1) (8,3) (.south 20) == some ((8,4),1)
#guard hall.dash (2,2) (6,8) (.west 20) == some ((2,8),4)
#guard hall.dash (2,2) (6,8) (.north 20) == some ((6,3),5)
#guard hall.dash (2,2) (6,8) (.south 20) == some ((6,9),1)
#guard hall.dash (2,2) (6,8) (.north 0) == some ((6,8),0)
#guard hall.dash (1,1) (8,5) (.east 0) == none
#guard hall.dash (1,1) (8,5) (.west 1) == none
#guard hall.dash (0,1) (2,3) (.east 1) == none
#guard hall.dash (1,0) (2,3) (.south 0) == none
#guard hall.dash (2,2) (13,4) (.west 2) == none

-- Walk the footprint one cell at a time on each of the 64 maps.
private def check (mask : Nat) (size : Point2) : Bool :=
  let cells := (List.range 6).map fun i => (i % 3,i / 3)
  let blocked := cells.filter fun p => mask.testBit (p.1 + 3*p.2)
  let plan : FloorPlan := ⟨⟨0,0,3,2⟩, blocked.map (fun p => ⟨p.1,p.2,1,1⟩)⟩
  let clear := fun p : Point2 =>
    (List.range size.1).all fun x => (List.range size.2).all fun y =>
      let c := (p.1+x,p.2+y)
      cells.contains c && !blocked.contains c
  cells.all fun start => GridMove.unitSteps.all fun step => (List.range 5).all fun distance =>
    let result := (List.range distance).foldl (fun (state : Point2 × Nat) _ =>
      match step.destination state.1 with
      | some q => if clear q then (q,state.2+1) else state
      | none => state) (start,0)
    let expected := if clear start then some result else none
    plan.dash size start (step.withDistance distance) == expected

#guard (List.range 64).all fun mask => [(1,1),(2,1),(1,2),(2,2)].all (check mask)

private def huge := 10^80
private def tunnel : FloorPlan := ⟨⟨0,0,huge,1⟩,[⟨huge-3,0,1,1⟩]⟩
#guard tunnel.dash (2,1) (0,0) (.east huge) == some ((huge-5,0),huge-5)
#guard tunnel.dash (1,1) (9,0) (.west huge) == some ((0,0),9)

end GamelibTest.Dash
