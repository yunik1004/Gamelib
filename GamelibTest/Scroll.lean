import Gamelib.Interaction.Scroll

open Gamelib
namespace GamelibTest.Scroll

private def view : ScrollView := ⟨⟨100,200,80,90⟩,⟨4,7,20,30⟩⟩
#guard view.reveal ⟨120,230,10,15⟩ (0,0) == some (10,15)
#guard view.reveal ⟨120,230,10,15⟩ (15,20) == some (15,20)
#guard view.reveal ⟨120,230,10,15⟩ (80,100) == some (20,30)
#guard view.reveal ⟨160,260,20,30⟩ (0,0) == some (60,60)
#guard view.reveal ⟨160,260,20,31⟩ (0,0) == none
#guard view.reveal ⟨100,200,21,1⟩ (0,0) == none
#guard view.reveal ⟨99,200,2,1⟩ (0,0) == none
#guard view.reveal ⟨100,200,0,1⟩ (0,0) == none
#guard view.window (1000,1000) == ⟨160,260,20,30⟩

private def menu : Panel Nat Bool Unit Point2 where
  viewport := view.content
  widgets := [
    {id := 1,frame := ⟨100,200,20,20⟩,handle := fun _ p => some p},
    {id := 2,frame := ⟨115,216,4,8⟩,enabled := fun _ => false,handle := fun _ _ => none},
    {id := 3,frame := ⟨150,269,20,20⟩,visible := id,handle := fun _ p => some p}]

#guard menu.revealFocus view.screen false 3 (0,0) == none
#guard menu.revealFocus view.screen true 3 (0,0) == some (50,59)
#guard menu.revealFocus view.screen true 2 (0,0) == none
#guard menu.revealFocus view.screen true 4 (0,0) == none

private def shown := menu.scrolled view.screen (10,15)
#guard shown.valid
#guard shown.widgets.map Widget.frame == [⟨4,7,10,5⟩,⟨9,8,4,8⟩]
#guard shown.binding.resolve true ⟨(),(),(4,7)⟩ == some (110,215)
#guard shown.binding.resolve true ⟨(),(),(9,8)⟩ == none
#guard shown.binding.resolve true ⟨(),(),(14,7)⟩ == none
#guard shown.binding.resolve true ⟨(),(),(3,7)⟩ == none

private def short : ScrollView := ⟨⟨4,7,2,3⟩,⟨11,20,20,30⟩⟩
#guard short.reveal short.content (10,30) == some (0,0)
#guard short.clip (10,30) ⟨0,0,100,100⟩ == ⟨11,20,2,3⟩

-- Enumerate legal vertical offsets and compare with the closest one.
private def check (n : Nat) :=
  let height := n % 7
  let span := n / 7 % 6
  let top := n / 42 % 8
  let size := n / 336 % 5
  let current := n / 1680 % 9
  let v : ScrollView := ⟨⟨0,1,1,height⟩,⟨0,7,1,span⟩⟩
  let target : Rect := ⟨0,top,1,size⟩
  let options := (List.range (height-span+1)).filter fun y =>
    (Rect.mk 0 (1+y) 1 (min height span)).fits target
  let cost := fun y => (current-y)+(y-current)
  match v.reveal target (0,current) with
  | none => options.isEmpty
  | some (x,y) => x == 0 && options.contains y && options.all fun z => cost y ≤ cost z

#guard (List.range 15120).all check

end GamelibTest.Scroll
