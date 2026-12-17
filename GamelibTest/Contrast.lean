import Gamelib.Interaction.MountContrast
import Gamelib.Interaction.Contrast
import Gamelib.Verification.Search

namespace GamelibTest.Contrast
open Gamelib

private def middle : Gamelib.Contrast := ⟨1/5,0,1,4⟩
private def caption : Gamelib.Contrast := ⟨1,0,1,9/2⟩

private def panel : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,100,100⟩
  widgets := [
    {id := 0, frame := ⟨0,0,20,20⟩, handle := fun _ _ => some ()},
    {id := 1, frame := ⟨20,0,20,20⟩, handle := fun _ _ => none, enabled := fun _ => false},
    {id := 2, frame := ⟨40,0,20,20⟩, handle := fun _ _ => none},
    {id := 3, frame := ⟨60,0,20,20⟩, handle := fun _ _ => none, visible := fun _ => false}]

private def style (bright : Bool) (id : Nat) : Option Gamelib.Contrast :=
  if !bright then caption.overlay 0 1 else
  match id with
  | 0 => some middle
  | 1 => some ⟨1,1,0,2⟩
  | _ => none

private def game : Gamelib.System Bool Bool Unit := ⟨false,fun _ a => some ⟨a,[]⟩⟩

#guard (panel.readable style).test false
#guard panel.contrastIssues style true == [.low 0 (1/5) 1 4,.invalid 1,.missing 2]
#guard ((game.violation [false,true] 1 [panel.readable style]).map (·.actions)) == some [true]

private def gray (v : UInt8) : RGB := ⟨v,v,v⟩

#guard (gray 51).relativeLuminance (fun v => (v.toNat : Rat) / 255) ==
  some (RGB.weighted (1/5) (1/5) (1/5))

example (c : RGB) (linear : UInt8 → Rat) {y : Rat}
    (ok : c.relativeLuminance linear = some y) : 0 ≤ y ∧ y ≤ 1 :=
  c.relativeLuminance_bounds linear ok

private def badges : Assembly Nat Nat RGB :=
  [⟨⟨0,"",gray 255⟩,[⟨0,1⟩,⟨1,2⟩]⟩,
   ⟨⟨1,"",gray 0⟩,[⟨0,2⟩]⟩,
   ⟨⟨2,"",⟨0,100,220⟩⟩,[]⟩]

private def level (item : Asset Nat RGB) : Rat :=
  if item.id == 0 then 1/2 else if item.id == 1 then 1/3 else 1

#guard badges.contrastAt Asset.content level 0 [0,0] (gray 0) 2 == some .fail
#guard badges.index.contrastAt Asset.content level 0 [1] (gray 0) 2 == some .pass
#guard badges.contrastAt Asset.content level 0 [] (gray 0) 11 == some .pass
#guard badges.contrastAt Asset.content level 0 [1] (gray 0) 0 == some .invalid
#guard badges.contrastAt Asset.content level 0 [2] (gray 0) 2 == none
#guard badges.index.contrastAt Asset.content level 3 [] (gray 0) 2 == none
#guard badges.contrastAt Asset.content (fun x => if x.id == 0 then 0 else 2)
  0 [1] (gray 0) 2 == none

end GamelibTest.Contrast
