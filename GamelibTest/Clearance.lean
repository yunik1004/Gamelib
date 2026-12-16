import Gamelib.Core.Grouping
import Gamelib.Interaction.Access

namespace GamelibTest.Clearance
open Gamelib

private def panel : Panel Nat Bool Unit Unit := ⟨⟨0,0,100,100⟩,[
  {id := 0, frame := ⟨0,0,100,100⟩, handle := fun _ _ => some ()},
  {id := 1, frame := ⟨24,0,52,100⟩, enabled := fun _ => false,
    visible := id, handle := fun _ _ => none}]⟩
#guard panel.smallTargets true (40,40) == []
#guard (panel.exposed true 0 (40,40)).isNone
#guard (panel.exposed false 0 (40,40)).isSome
#guard (panel.exposed true 0 (24,100)).isSome
#guard (panel.exposed true 1 (1,1)).isNone
#guard (panel.exposed false 0 (0,1)).isNone
#guard (panel.exposed false 8 (1,1)).isNone
#guard ({panel with widgets := panel.widgets ++ panel.widgets}).exposed false 0 (1,1) == none

#guard panel.pointerGaps true (40,40) == some [0]
#guard panel.pointerGaps true (24,100) == some []
#guard panel.pointerGaps false (100,100) == some []
#guard panel.pointerGaps false (0,1) == none
#guard panel.pointerGaps false (1,0) == none
#guard ({panel with widgets := panel.widgets ++ panel.widgets}).pointerGaps true (1,1) == none
#guard ({panel with viewport := ⟨0,0,99,100⟩}).pointerGaps false (1,1) == none

-- Two front layers jointly hide the first two buttons. The last is unbound.
private def layers : Panel Nat Unit Unit Unit := ⟨⟨2,3,6,2⟩,[
  {id := 9, frame := ⟨2,3,4,2⟩, handle := fun _ _ => none},
  {id := 5, frame := ⟨4,3,2,2⟩, handle := fun _ _ => none},
  {id := 1, frame := ⟨2,3,2,2⟩, enabled := fun _ => false, handle := fun _ _ => none},
  {id := 2, frame := ⟨4,3,4,2⟩, handle := fun _ _ => none}]⟩
#guard layers.pointerGaps () (1,1) == some [9,5]
#guard layers.pointerGaps () (5,1) == some [9,5,2]

private def compareGaps (mask : Nat) :=
  let board : Rect := ⟨1,2,3,3⟩
  let base : Widget Nat Unit Unit Unit :=
    {id := 0, frame := board, handle := fun _ _ => none}
  let widgets := (List.range 9).map fun i =>
    {base with
      id := i+1, frame := ⟨1+i%3,2+i/3,1,1⟩,
      visible := fun _ => mask.testBit i, enabled := fun _ => false}
  let p : Panel Nat Unit Unit Unit := ⟨board,base::widgets⟩
  [1,2,3].all fun w => [1,2,3].all fun h =>
    let scan := board.findPatch (w,h) fun pt => p.hit () pt == some 0
    p.pointerGaps () (w,h) == some (if scan.isSome then [] else [0])

#guard (List.range 512).all compareGaps

private def outer : Rect := ⟨10,10,1000000,1000000⟩
#guard outer.findSpace [⟨10,10,400,1000000⟩,⟨10,10,1000000,30⟩] (50,50) ==
  some ⟨410,40,50,50⟩
#guard outer.findSpace [⟨0,0,10,10⟩] (1,1) == some ⟨10,10,1,1⟩

-- Check the exact first fit in the original order, including off-screen edges.
private def compareSpace (mask : Nat) :=
  let view : Rect := ⟨2,3,5,4⟩
  let choices : List Rect := [⟨3,1,1,1⟩,⟨2,3,1,1⟩,⟨5,4,1,1⟩,⟨2,4,1,1⟩,
    ⟨3,1,1,1⟩,⟨1,3,1,3⟩,⟨4,3,0,2⟩,⟨6,6,4,3⟩]
  let blocks := choices.zipIdx.filterMap fun (r,i) => if mask.testBit i then some r else none
  let xs := view.x :: blocks.map fun b => b.x+b.width
  let ys := view.y :: blocks.map fun b => b.y+b.height
  (List.range 7).all fun w => (List.range 6).all fun h =>
    let original := xs.flatMap fun x => ys.map fun y => Rect.mk x y w h
    view.findSpace blocks (w,h) == original.find? (view.clear blocks)

#guard (List.range 256).all compareSpace
#guard distinctFirst ["left","right","left","center","right"] == ["left","right","center"]

private def repeated := List.replicate 2000 (Rect.mk 10 10 10 10)
#guard outer.findSpace repeated (20,20) == some ⟨10,20,20,20⟩
#guard outer.findSpace repeated (1000001,1) == none

-- Compare all arrangements of unit blockers against a direct scan of every origin.
private def compareScan (mask : Nat) :=
  let board : Rect := ⟨1,2,3,3⟩
  let cells := (List.range 9).map fun i => Rect.mk (1+i%3) (2+i/3) 1 1
  let blocks := cells.zipIdx.filterMap fun (r,i) => if mask.testBit i then some r else none
  [1,2,3].all fun w => [1,2,3].all fun h =>
    let scan := cells.any fun r => board.clear blocks {r with width := w,height := h}
    (board.findSpace blocks (w,h)).isSome == scan

#guard (List.range 512).all compareScan

-- Compare the exact first rectangle with all possible origins on an offset grid.
private def comparePatch (mask : Nat) :=
  let board : Rect := ⟨10,20,3,3⟩
  let cells := (List.range 9).map fun i => (10+i%3,20+i/3)
  let test := fun (pt : Point2) => mask.testBit ((pt.2-20)*3 + (pt.1-10))
  let regions := (cells.filter test).map fun pt => Rect.mk pt.1 pt.2 1 1
  (List.range 5).all fun w => (List.range 5).all fun h =>
    let areas := cells.map fun pt => Rect.mk pt.1 pt.2 w h
    let expected := areas.find? fun area =>
      board.fits area && cells.all fun pt => !area.contains pt || test pt
    board.findPatch (w,h) test == expected &&
      board.findRegionPatch regions (w,h) (fun pt => regions.any (·.contains pt)) == expected

example : (List.range 512).all comparePatch = true := by native_decide

-- Exhaust all scales and positions independently of the binary search.
private def compareLargest (mask : Nat) :=
  let board : Rect := ⟨7,11,3,3⟩
  let cells := (List.range 9).map fun i => (7+i%3,11+i/3)
  let test := fun (pt : Point2) => mask.testBit ((pt.2-11)*3 + (pt.1-7))
  let regions := (cells.filter test).map fun pt => Rect.mk pt.1 pt.2 1 1
  (List.range 5).all fun w => (List.range 5).all fun h =>
    let expected := [3,2,1].findSome? fun n =>
      let areas := cells.map fun pt => Rect.mk pt.1 pt.2 (n*w) (n*h)
      (areas.find? fun area =>
        board.fits area && cells.all fun pt => !area.contains pt || test pt).map (n,·)
    board.largestPatch (w,h) test == expected &&
      board.largestRegionPatch regions (w,h) (fun pt => regions.any (·.contains pt)) == expected

example : (List.range 512).all compareLargest = true := by native_decide

#guard (Rect.mk 0 0 0 2).largestPatch (1,1) (fun _ => true) == none
#guard (Rect.mk 2 3 11 6).largestPatch (4,2) (fun _ => true) == some (2,⟨2,3,8,4⟩)
#guard (Rect.mk 2 3 11 6).largestPatch (2,1) (fun _ => true) == some (5,⟨2,3,10,5⟩)

-- The first failing row takes priority over the leftmost column.
private def compareFirst (mask : Nat) :=
  let view : Rect := ⟨7,11,3,3⟩
  let cells := (List.range 9).map fun i => view.offset (i%3,i/3)
  let marked := fun (pt : Point2) => mask.testBit ((pt.2-11)*3 + (pt.1-7))
  let blocks := (cells.filter marked).reverse.map fun p => Rect.mk p.1 p.2 1 1
  let check := fun (p : Point2) => if marked p then some (100*p.2+p.1) else none
  view.firstRegionIssue blocks check == cells.findSome? fun p => (check p).map (p,·)

example : (List.range 512).all compareFirst = true := by native_decide

private def banner : Rect := ⟨900000,42,300000,50⟩
#guard outer.firstRegionIssue [banner,banner] (fun p =>
  if banner.contains p then some (p.1+p.2) else none) == some ((900000,42),900042)
#guard (Rect.mk 4 5 0 6).firstRegionIssue [] (fun _ => some ()) == none

-- Compare ordered samples with an independent scan of every viewport pixel.
private def compareSamples (mask : Nat) :=
  let choices : List Rect := [⟨0,0,4,5⟩,⟨3,4,2,1⟩,⟨4,1,1,1⟩,⟨0,5,1,1⟩,
    ⟨3,4,2,1⟩,⟨5,6,0,0⟩,⟨7,8,1,1⟩,⟨1,4,2,10⟩]
  let rs := choices.zipIdx.filterMap fun (r,i) => if mask.testBit i then some r else none
  (List.range 6).all fun w => (List.range 6).all fun h =>
    let view := Rect.mk 2 3 w h
    let pixels := (List.range h).flatMap fun y =>
      (List.range w).map fun x => view.offset (x,y)
    let expected := pixels.filter fun (x,y) =>
      (x == view.x || rs.any fun r => x == r.x || x == r.x+r.width) &&
      (y == view.y || rs.any fun r => y == r.y || y == r.y+r.height)
    let reversed := (view.sampleAxes rs).foldl (fun acc p => p :: acc) []
    view.sampleCount rs == expected.length && view.samplePoints rs == expected &&
      reversed.reverse == expected

#guard (List.range 256).all compareSamples

-- Count a dense grid and stop in its first row without building the full list.
private def diagonal := (List.range 2000).map fun i => Rect.mk (2*i) (2*i) 1 1
private def full : Rect := ⟨0,0,4000,4000⟩
#guard full.sampleCount diagonal == 16000000
#guard (Rect.mk 7 7 8 8).sampleCount diagonal == 64
#guard full.firstRegionIssue diagonal (fun p => if p.1 == 3 then some p.2 else none) ==
  some ((3,0),0)

end GamelibTest.Clearance
