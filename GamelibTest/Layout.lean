import Gamelib.Interaction.Layout

open Gamelib
namespace GamelibTest.Layout

private def view : Rect := ⟨100,30,24,15⟩
private def margins : Insets := ⟨3,2,2,3⟩
#guard view.inset margins == some ⟨103,32,19,10⟩
#guard (Rect.mk 0 0 5 6).inset margins == none
#guard (Rect.mk 0 0 6 5).inset margins == none
#guard (Rect.mk 0 0 6 6).inset margins == some ⟨3,2,1,1⟩

private def box : FrameSpec := ⟨.center 6,.center 3,margins⟩
#guard box.minimum == some (11,8)
#guard box.place view == some ⟨109,35,6,3⟩
#guard box.place ⟨0,0,11,8⟩ == some ⟨3,2,6,3⟩
#guard box.place ⟨0,0,11,7⟩ == none
#guard box.place ⟨0,0,10,8⟩ == none
#guard ({box with horizontal := .trailing 0}).minimum == none
#guard ({box with vertical := .leading 0}).place view == none
#guard (FrameSpec.mk .fill .fill margins).place view == view.inset margins
#guard (FrameSpec.mk (.trailing 1) (.leading 2) margins).place view == some ⟨121,32,1,2⟩
#guard (FrameSpec.mk (.leading 4) (.trailing 1) margins).place view == some ⟨103,41,4,1⟩

private def panel : Panel Nat Bool Unit Unit where
  viewport := view
  widgets := [
    {id := 1,frame := ⟨103,32,19,10⟩,handle := fun _ _ => some ()},
    {id := 2,frame := ⟨103,32,20,10⟩,enabled := fun _ => false,handle := fun _ _ => none},
    {id := 3,frame := ⟨102,32,1,1⟩,visible := id,handle := fun _ _ => none}]

#guard panel.valid
#guard panel.outsideSafe false margins == [2]
#guard panel.outsideSafe true margins == [2,3]
#guard panel.outsideSafe true {} == []
#guard panel.outsideSafe true {bottom := 15} == [1,2,3]

private def rows : StackLayout := {gap := 2}
private def cols : StackLayout := ⟨.horizontal,3⟩
#guard rows.required [2,5,4] == 15
#guard rows.place view [2,5,4] == some [⟨100,30,24,2⟩,⟨100,34,24,5⟩,⟨100,41,24,4⟩]
#guard cols.place view [8,13] == some [⟨100,30,8,15⟩,⟨111,30,13,15⟩]
#guard cols.place view [8,14] == none
#guard rows.place view [2,0,4] == none
#guard rows.place ⟨0,0,0,15⟩ [1] == none
#guard rows.place ⟨0,0,0,0⟩ [] == some []
#guard rows.fitGap view [] == some 2
#guard rows.fitGap view [15] == some 2
#guard rows.fitGap view [16] == none
#guard rows.fitGap view [0] == none
#guard rows.fitGap view [1,1] == some 2
#guard rows.fitGap view [5,5,2] == some 1
#guard cols.fitGap view [8,16] == some 0
#guard cols.fitGap view [8,17] == none

-- Compare gap selection with trying each permitted spacing on small viewports.
private def compareGaps (axis : StackAxis) (n : Nat) :=
  let stack : StackLayout := ⟨axis,n % 6⟩
  let rect : Rect := ⟨7,9,n / 6 % 11,n / 66 % 11⟩
  let sizes := [n / 726 % 4,n / 2904 % 4,1]
  let valid := (List.range (stack.gap+1)).filter fun g =>
    ({stack with gap := g}).place rect sizes |>.isSome
  stack.fitGap rect sizes == valid.getLast?

#guard [StackAxis.horizontal,.vertical].all fun a => (List.range 11616).all (compareGaps a)

end GamelibTest.Layout
