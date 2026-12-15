import Gamelib.Interaction.ScrollClear

open Gamelib
namespace GamelibTest.ScrollClear

private def view : ScrollView := ⟨⟨10,20,100,500⟩,⟨4,8,100,100⟩⟩
private def row : Rect := ⟨10,120,100,20⟩
private def header : Rect := ⟨0,0,120,28⟩
private def footer : Rect := ⟨4,88,100,40⟩
#guard view.revealClear row [] [header,footer] (0,100) == some (0,80)
#guard view.revealClear row [] [header,footer] (0,0) == some (0,40)
#guard view.revealClear row [⟨10,140,100,40⟩] [header,footer] (0,0) == some (0,80)
#guard view.revealClear row [⟨10,140,100,41⟩] [header,footer] (0,0) == none
#guard view.revealClear row [] [view.screen] (0,0) == none
#guard view.revealClear row [] [⟨4,8,0,100⟩] (0,0) == some (0,20)
#guard view.revealClear ⟨9,120,100,20⟩ [] [] (0,0) == none
#guard view.revealClear ⟨10,120,0,20⟩ [] [] (0,0) == none

private def panel : Panel Nat Bool Unit Unit where
  viewport := view.content
  widgets := [{id := 1,frame := row,enabled := id,handle := fun _ _ => some ()}]
#guard panel.revealFocusClear view.screen true 1 [] [footer] (0,0) == some (0,40)
#guard panel.revealFocusClear view.screen false 1 [] [footer] (0,0) == none

private def long : ScrollView := ⟨⟨0,0,30,10^15⟩,⟨4,8,100,100⟩⟩
#guard long.revealClear ⟨0,10^14,30,10⟩ [] [footer] (0,0) == some (0,10^14-70)

-- Check all legal offsets directly, including diagonal moves and ties.
private def check (n : Nat) :=
  let v : ScrollView := ⟨⟨3,5,6,6⟩,⟨2,3,4,4⟩⟩
  let t : Rect := ⟨3+n%5,5+n/5%5,2,2⟩
  let b : Rect := ⟨n/25%7,1+n/175%7,3,3⟩
  let start := (n/1225%3,n/3675%3)
  let extra := if n%2 == 0 then [Rect.mk 5 7 1 1] else []
  let blocks := [b,Rect.mk 5 6 1 1]
  let good := fun p => (t :: extra).all fun a =>
    (v.window p).fits a && blocks.all fun r => !(v.clip p a).overlaps r
  let legal := (Rect.mk 0 0 3 3).points.filter good
  match v.revealClear t extra blocks start with
  | none => legal.isEmpty
  | some p => legal.contains p && legal.all fun q => CameraRig.travel p start ≤ CameraRig.travel q start

#guard (List.range 11025).all check

end GamelibTest.ScrollClear
