import Gamelib.Interaction.Access.LargestExposure
import Gamelib.Interaction.Scroll

namespace GamelibTest.Exposure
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

private def slice := panel.clip ⟨20,0,60,100⟩
#guard slice.pointerGaps true (5,1) == none
#guard slice.trimToViewport.pointerGaps true (5,1) == some [0]
#guard slice.trimToViewport.pointerGaps true (4,100) == some []
#guard slice.trimToViewport.pointerGaps false (60,100) == some []
#guard (panel.clip ⟨24,0,52,100⟩).trimToViewport.pointerGaps true (1,1) == some [0]

-- Two front layers jointly hide the first two buttons. The last is unbound.
private def layers : Panel Nat Unit Unit Unit := ⟨⟨2,3,6,2⟩,[
  {id := 9, frame := ⟨2,3,4,2⟩, handle := fun _ _ => none},
  {id := 5, frame := ⟨4,3,2,2⟩, handle := fun _ _ => none},
  {id := 1, frame := ⟨2,3,2,2⟩, enabled := fun _ => false, handle := fun _ _ => none},
  {id := 2, frame := ⟨4,3,4,2⟩, handle := fun _ _ => none}]⟩
#guard layers.pointerGaps () (1,1) == some [9,5]
#guard layers.pointerGaps () (5,1) == some [9,5,2]

#guard panel.largestExposed true 0 (2,1) == some (12,⟨0,0,24,12⟩)
#guard panel.largestExposed false 0 (2,1) == some (50,⟨0,0,100,50⟩)
#guard panel.largestExposed true 0 (0,1) == none
#guard panel.largestExposed true 0 (1,0) == none
#guard panel.largestExposed true 1 (1,1) == none
#guard (panel.prepareExposure false 1).isNone
#guard (panel.prepareExposure true 1).isNone
#guard (panel.prepareExposure true 2).isNone
#guard ({panel with widgets := panel.widgets ++ panel.widgets}).largestExposed true 0 (1,1) == none
#guard (slice.prepareExposure true 0).isNone
#guard slice.trimToViewport.largestExposed true 0 (1,1) == some (4,⟨20,0,4,4⟩)
#guard (layers.prepareExposure () 9).isSome
#guard layers.largestExposed () 9 (1,1) == none
#guard layers.largestExposed () 2 (1,1) == some (2,⟨4,3,2,2⟩)
#guard layers.largestActionArea () 2 () () (1,1) == none

private def giant : Panel Nat Unit Unit Unit := ⟨⟨0,0,10^36,10^36⟩,[
  {id := 0, frame := ⟨0,0,10^36,10^36⟩, handle := fun _ _ => none},
  {id := 1, frame := ⟨0,0,10^36-7,10^36⟩, enabled := fun _ => false, handle := fun _ _ => none}]⟩

example : giant.largestExposed () 0 (2,1) = some (3,⟨10^36-7,0,6,3⟩) := by native_decide

private def compareGaps (mask : Nat) :=
  let board : Rect := ⟨1,2,3,3⟩
  let base : Widget Nat Unit Unit Unit :=
    {id := 0, frame := board, handle := fun _ _ => none}
  let widgets := (List.range 9).map fun i =>
    {base with
      id := i+1, frame := ⟨1+i%3,2+i/3,1,1⟩,
      visible := fun _ => mask.testBit i, enabled := fun _ => false}
  let p : Panel Nat Unit Unit Unit := ⟨board,base::widgets⟩
  let prepared := p.prepareExposure () 0
  [1,2,3].all fun w => [1,2,3].all fun h =>
    let largest := p.largestExposed () 0 (w,h)
    let expected := [3,2,1].find? fun n =>
      board.points.any fun origin =>
        let r := Rect.mk origin.1 origin.2 (n*w) (n*h)
        board.fits r && r.points.all fun pt => !mask.testBit ((pt.2-2)*3+(pt.1-1))
    let scan := board.findPatch (w,h) fun pt => p.hit () pt == some 0
    (prepared.bind (· (w,h))) == p.exposed () 0 (w,h) &&
      largest.map Prod.fst == expected &&
      (largest.all fun (n,r) => p.exposed () 0 (n*w,n*h) == some r) &&
      p.pointerGaps () (w,h) == some (if scan.isSome then [] else [0])

example : (List.range 512).all compareGaps = true := by native_decide

#guard (layers.prepareExposures ()).map (·.exposed (1,1)) ==
  some [(9,none),(5,none),(2,some ⟨4,3,1,1⟩)]
#guard (layers.prepareExposures ()).map (·.largestExposed (1,1)) ==
  some [(9,none),(5,none),(2,some (2,⟨4,3,2,2⟩))]
#guard (layers.prepareExposures ()).bind (·.pointerGaps (5,1)) == some [9,5,2]
#guard (layers.prepareExposures ()).bind (·.pointerGaps (0,1)) == none
#guard (layers.prepareExposures ()).bind (·.pointerGaps (1,0)) == none
#guard (layers.prepareExposures ()).map (·.exposed (0,1)) == some [(9,none),(5,none),(2,none)]
#guard (layers.pointerGapTest (1,1)).any (fun test => test () == some 9)
#guard (({layers with widgets := []} : Panel Nat Unit Unit Unit).prepareExposures ()).any fun (idx : Panel.ExposureIndex Nat) =>
  idx.pointerGaps (1,1) == some [] && idx.exposed (1,1) == []
#guard (slice.prepareExposures true).isNone
#guard (({panel with widgets := panel.widgets ++ panel.widgets}).prepareExposures false).isNone

-- Each widget has three positions and three states (hidden, disabled or enabled).
-- Compare all result rows, including the first failing ID, with single-widget queries.
private def compareBatch (code : Nat) : Bool :=
  let widgets := [8,1,7,3].zipIdx.map fun (id,i) =>
    let n := code / (9^i)
    let state := n/3%3
    Widget.mk id ⟨n%3,1,2,2⟩ (fun _ : Unit => state != 0)
      (fun _ => state == 2) (fun _ : Unit => fun _ => some ())
  let p : Panel Nat Unit Unit Unit := ⟨⟨0,1,4,2⟩,widgets⟩
  (p.prepareExposures ()).any fun idx =>
    [(1,1),(1,2),(2,1),(3,2)].all fun size =>
      let ids := p.focusOrder ()
      let gaps := ids.filter fun id => (p.exposed () id size).isNone
      idx.exposed size == ids.map (fun id => (id,p.exposed () id size)) &&
        idx.largestExposed size == ids.map (fun id => (id,p.largestExposed () id size)) &&
        idx.pointerGaps size == some gaps && p.pointerGaps () size == some gaps &&
        (p.pointerGapTest size).any (fun test => test () == gaps.head?)

example : (List.range (9^4)).all compareBatch = true := by native_decide

end GamelibTest.Exposure
