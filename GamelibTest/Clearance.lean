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
end GamelibTest.Clearance
