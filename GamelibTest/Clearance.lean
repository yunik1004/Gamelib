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

private def outer : Rect := ⟨10,10,1000000,1000000⟩
#guard outer.findSpace [⟨10,10,400,1000000⟩,⟨10,10,1000000,30⟩] (50,50) ==
  some ⟨410,40,50,50⟩
#guard outer.findSpace [⟨0,0,10,10⟩] (1,1) == some ⟨10,10,1,1⟩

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

end GamelibTest.Clearance
