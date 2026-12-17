import Gamelib.Interaction.Pointer.Aim

namespace GamelibTest.PointerAim
open Gamelib

private def view : Rect := ⟨1,1,7,7⟩
private def panel : RegionPanel Nat Bool Unit Nat :=
  ⟨view,[
    {id := 0,frame := view,fallback := fun _ => some 0,
      regions := [(⟨7,7,1,1⟩,fun _ => some 1)]},
    {id := 1,frame := ⟨2,2,1,1⟩,visible := id,enabled := fun _ => false}]⟩

-- Only one corner of each failing square disagrees with the center.
#guard panel.aimRadius? false 0 () 0 (4,4) == some 2
#guard panel.aimIssue false 0 () 0 (4,4) 3 == some (.area (.pixel (7,7) .wrongAction))
#guard panel.aimRadius? true 0 () 0 (4,4) == some 1
#guard panel.aimIssue true 0 () 0 (4,4) 2 == some (.area (.pixel (2,2) (.blocked 1)))
#guard panel.aimIssue true 1 () 0 (2,2) 0 == some (.area (.pixel (2,2) .disabled))
#guard panel.aimRadius? true 1 () 0 (2,2) == none
#guard panel.aimRadius? false 0 () 1 (7,7) == some 0
#guard panel.aimIssue false 0 () 0 (1,1) 1 == some (.area (.pixel (0,0) .outside))
#guard panel.aimIssue false 0 () 0 (1,1) 2 == some .negativeCoordinate
#guard ({panel with widgets := panel.widgets ++ panel.widgets}).aimIssue false 0 () 0 (4,4) 0 ==
  some (.area .invalidPanel)

-- An enabled overlay dispatches the same action but intercepts the intended widget.
private def overlay : RegionPanel Nat Bool Unit Nat :=
  {panel with widgets := panel.widgets ++
    [{id := 2,frame := ⟨5,4,1,1⟩,fallback := fun _ => some 0}]}

#guard overlay.panel.binding.resolve false ⟨(),(),(5,4)⟩ == some 0
#guard overlay.aimIssue false 0 () 0 (4,4) 1 == some (.area (.pixel (5,4) (.blocked 2)))
#guard overlay.aimRadius? false 0 () 0 (4,4) == some 0

-- Check each offset directly, without region samples or binary search.
private def passes (state : Bool) (action x y r : Nat) : Bool :=
  decide (r ≤ x ∧ r ≤ y) &&
    (List.range (2*r+1)).all fun dy =>
      (List.range (2*r+1)).all fun dx =>
        let point := (x-r+dx,y-r+dy)
        panel.panel.hit state point == some 0 &&
          panel.panel.binding.resolve state ⟨(),(),point⟩ == some action

#guard [false,true].all fun state =>
  [0,1].all fun action =>
    (List.range 9).all fun x =>
      (List.range 9).all fun y =>
        let radii := (List.range 9).filter (passes state action x y)
        panel.aimRadius? state 0 () action (x,y) == radii.getLast?

private def wide : RegionPanel Nat Unit Unit Nat :=
  let screen := Rect.mk 0 0 (2 * 10^12 + 1) (2 * 10^12 + 1)
  ⟨screen,[{id := 0,frame := screen,fallback := fun _ => some 0}]⟩

#guard wide.aimRadius? () 0 () 0 (10^12,10^12) == some (10^12)
#guard wide.aimRadius? () 0 () 0 (10^12+1,10^12) == some (10^12-1)

end GamelibTest.PointerAim
