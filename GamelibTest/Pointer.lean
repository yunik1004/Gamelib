import Gamelib.Interaction.Pointer

namespace GamelibTest.Pointer
open Gamelib

-- At first the overlay consumes both clicks. Only the last pixel opens the tray
-- after the overlay disappears.
private def panel : Panel Nat Nat Bool Nat := ⟨⟨10,20,4,2⟩,[
  { id := 0, frame := ⟨10,20,4,2⟩,
    handle := fun k pt => if k && pt == (13,21) then some 2 else some 0 },
  { id := 1, frame := ⟨10,20,4,2⟩, visible := (· == 0), handle := fun _ _ => some 1 }]⟩

private def game : Gamelib.System Nat Nat Nat := ⟨0,fun s a =>
  if a == s + 1 then some ⟨a,[a]⟩ else none⟩

private def required (s : Nat) : List (ActionProbe Nat Bool Nat Nat Nat) :=
  if s == 2 then [⟨0,true,2,(1,1),fun _ => true⟩] else []

#guard panel.pointerInputs [] == []
#guard (panel.pointerInputs [false,true,true]).map (fun i => (i.control,i.value)) ==
  [(false,(10,20)),(true,(13,21))]
#guard ({ panel with viewport := ⟨10,20,0,2⟩ }.pointerInputs [true]).isEmpty
#guard ({ panel with viewport := ⟨10,20,4,0⟩ }.pointerInputs [true]).isEmpty
#guard panel.findPointerIssue game [false] required 2 matches .unreachable
#guard panel.findPointerIssue game [true] required 1 matches .cutoff
#guard panel.findPointerIssue game [true] required 2 matches
  .found [⟨(),true,(10,20)⟩,⟨(),true,(13,21)⟩]
#guard panel.findPointerIssue game [] required 2 matches .unreachable
#guard panel.findPointerIssue game [] (fun _ => required 2) 0 matches .found []

-- Unbound and disabled overlays still block the widget underneath.
private def blocked : Panel Nat Bool Unit Nat := ⟨⟨0,0,2,1⟩,[
  { id := 0, frame := ⟨0,0,2,1⟩, handle := fun _ _ => some 0 },
  { id := 1, frame := ⟨0,0,1,1⟩, enabled := id, handle := fun _ _ => none }]⟩

#guard (blocked.pointerInputs [()]).map Input.value == [(0,0),(1,0)]
#guard [false,true].all fun s =>
  (blocked.pointerInputs [()]).map (blocked.binding.resolve s) == [none,some 0]

-- Compare shortest failures against every pointer input. Six bits select
-- lower-layer actions and six select the upper layer's bound positions.
private def compare (mask : Nat) :=
  let index := fun (pt : Point2) => pt.1 + 3*pt.2
  let view : Rect := ⟨0,0,3,2⟩
  let p : Panel Nat Nat Unit Nat := ⟨view,[
    { id := 0, frame := view, handle := fun _ pt =>
        if mask.testBit (index pt) then some 2 else some 0 },
    { id := 1, frame := view, visible := (· == 0), handle := fun _ pt =>
        if mask.testBit (6 + index pt) then some 1 else none }]⟩
  let tests := fun s => if s == 2 then
    [({widget := 0,control := (),expected := 0,size := (1,1)} : ActionProbe Nat Unit Nat Nat Nat)]
    else []
  let all := (List.range 6).map fun n => (⟨(),(),(n%3,n/3)⟩ : Input Unit Unit Point2)
  let small := p.pointerInputs [()]
  small.length ≤ 4 &&
    (all.all fun i => small.any fun j =>
      [0,1,2].all fun s => p.binding.resolve s i == p.binding.resolve s j) &&
    p.findPointerIssue game [()] tests 2 == p.findActionIssue game tests all 2

example : (List.range 4096).all compare = true := by native_decide

private def layout : RegionPanel Nat Nat Bool Nat := ⟨panel.viewport,[
  {id := 0, frame := panel.viewport, fallback := fun _ => some 0,
    regions := [(⟨13,21,1,1⟩,fun k => if k then some 2 else some 0)]},
  {id := 1, frame := panel.viewport, visible := (· == 0), fallback := fun _ => some 1}]⟩

#guard layout.pointerInputs [false,true,true] == panel.pointerInputs [false,true,true]
#guard layout.findPointerIssue game [true] required 2 == panel.findPointerIssue game [true] required 2
#guard layout.findPointerIssue game [true] required 1 matches .cutoff
#guard layout.findPointerIssue game [false] required 2 matches .unreachable
#guard layout.pointerInputs [] == []
#guard ({layout with viewport := ⟨10,20,0,2⟩}.pointerInputs [true]).isEmpty
#guard ({layout with viewport := ⟨10,20,4,0⟩}.pointerInputs [true]).isEmpty

private def large : RegionPanel Nat Unit Unit Nat :=
  ⟨⟨1,1,1000000,1000000⟩,[
    {id := 0, frame := ⟨1,1,1000000,1000000⟩, fallback := fun _ => some 3,
      regions := [(⟨0,0,2,2⟩,fun _ => none),
        (⟨1,1,3,1⟩,fun _ => some 1),(⟨1000000,1000000,2,2⟩,fun _ => some 2)]}]⟩

#guard (large.pointerInputs [()]).map Input.value == [(1,1),(2,1),(4,1),(1000000,1000000)]
#guard (large.pointerInputs [()]).map (large.panel.binding.resolve ()) ==
  [none,some 1,some 3,some 2]

#guard large.actionArea () 0 () 3 (999999,999998) == some ⟨1,2,999999,999998⟩
#guard (large.actionArea () 0 () 3 (1000000,999999)).isNone
#guard large.actionArea () 0 () 2 (1,1) == some ⟨1000000,1000000,1,1⟩
#guard (large.actionArea () 0 () 2 (0,1)).isNone
#guard (large.actionArea () 9 () 3 (1,1)).isNone
#guard ({large with widgets := large.widgets ++ large.widgets}.actionArea () 0 () 3 (1,1)).isNone
#guard (layout.actionArea 0 0 true 2 (1,1)).isNone
#guard (layout.actionArea 1 1 true 1 (1,1)).isNone
#guard layout.actionArea 1 0 false 0 (4,2) == some panel.viewport

-- A strip with a different action on one control joins its neighbors on the other.
private def split : RegionPanel Nat Bool Bool Nat := ⟨⟨4,2,8,3⟩,[
  {id := 0, frame := ⟨4,2,8,3⟩,fallback := fun _ => some 0,
    regions := [(⟨6,2,1,3⟩,fun k => if k then none else some 0)]},
  {id := 1, frame := ⟨10,3,1,1⟩, visible := id, enabled := fun _ => false,
    fallback := fun _ => some 0}]⟩

#guard split.actionArea false 0 false 0 (8,3) == some split.viewport
#guard split.actionArea false 0 true 0 (5,3) == some ⟨7,2,5,3⟩
#guard (split.actionArea true 0 true 0 (5,3)).isNone
#guard (split.actionArea true 1 false 0 (1,1)).isNone
#guard split.actionArea true 0 false 0 (6,3) == some ⟨4,2,6,3⟩

-- Vary two overlapping regions and a moving overlay, including empty and clipped regions.
private def compareRegions (code : Nat) :=
  let rect := fun n => Rect.mk (n%4) (n/4) (n%3) (1 + n%2)
  let view : Rect := ⟨1,1,4,3⟩
  let p : RegionPanel Nat Nat Bool Nat := ⟨view,[
    {id := 0, frame := view, fallback := fun _ => some 0,
      regions := [(rect (code%16),fun _ => none),
        (rect (code/16%16),fun k => if k then some 2 else some 1)]},
    {id := 1, frame := ⟨1+code/256%4,1+code/1024%3,1,1⟩,
      visible := (· == 0), fallback := fun _ => some 1}]⟩
  let controls := [false,true]
  p.actionArea 0 0 false 0 (2,2) == p.panel.actionArea 0 0 false 0 (2,2) &&
    p.actionArea 1 0 true 2 (1,1) == p.panel.actionArea 1 0 true 2 (1,1) &&
    p.pointerInputs controls == p.panel.pointerInputs controls &&
    p.findPointerIssue game controls required 2 == p.panel.findPointerIssue game controls required 2

example : (List.range 3072).all compareRegions = true := by native_decide

#guard split.largestActionArea false 0 false 0 (2,1) == some (3,⟨4,2,6,3⟩)
#guard split.largestActionArea false 0 true 0 (2,1) == some (2,⟨7,2,4,2⟩)
#guard split.largestActionArea true 0 true 0 (2,1) == some (1,⟨4,2,2,1⟩)
#guard split.panel.largestActionArea true 0 true 0 (2,1) == some (1,⟨4,2,2,1⟩)
#guard (split.largestActionArea true 1 true 0 (1,1)).isNone
#guard (split.largestActionArea false 1 true 0 (1,1)).isNone
#guard (split.largestActionArea false 0 true 0 (0,1)).isNone
#guard (split.largestActionArea false 0 true 0 (1,0)).isNone
#guard (split.largestActionArea false 0 true 0 (1,4)).isNone
#guard (split.largestActionArea false 0 true 2 (1,1)).isNone
#guard large.largestActionArea () 0 () 3 (1,1) == some (999999,⟨1,2,999999,999999⟩)

end GamelibTest.Pointer
