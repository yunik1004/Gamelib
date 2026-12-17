import Gamelib.Presentation.ContentRepair.Colors

namespace GamelibTest.SharedColors
open Gamelib

private abbrev Look := Visual Nat Nat RGB
private abbrev Rule := VisualRule Nat Nat Nat RGB
private abbrev Spec := MountSpec Nat Nat Rule
private abbrev Scene := Assembly Nat Nat Look

private def black : RGB := ⟨0,0,0⟩
private def red : RGB := ⟨255,0,0⟩
private def green : RGB := ⟨0,255,0⟩
private def blue : RGB := ⟨0,0,255⟩

-- Both carriers use the same two lights, with their sockets swapped.
private def rig (left right : RGB) : Scene :=
  [⟨⟨0,"front",⟨0,1,blue⟩⟩,[⟨1,2⟩,⟨2,3⟩]⟩,
   ⟨⟨1,"rear",⟨0,1,red⟩⟩,[⟨1,3⟩,⟨2,2⟩]⟩,
   ⟨⟨2,"left",⟨2,3,left⟩⟩,[]⟩,
   ⟨⟨3,"right",⟨2,4,right⟩⟩,[]⟩,
   ⟨⟨4,"spare",⟨2,3,blue⟩⟩,[]⟩]

private def original := rig black green
private def rules (a b c d : List RGB) : List Spec :=
  [⟨0,[1],[.palette a],none⟩,⟨1,[1],[.palette b],none⟩,
   ⟨1,[2],[.palette c],some []⟩,⟨0,[2],[.palette d],some []⟩]

private def errors (parts : Scene) (specs : List Spec) :=
  match parts.repairColors specs with
  | .ok _ => []
  | .error issues => issues

private def shared := rules [green,red] [black,red] [red,green] [red]
#guard (original.repairColors []).toOption == some original
#guard (original.repairColors shared).toOption == some (rig green red)
#guard (original.repairColors shared.reverse).toOption == some (rig red red)
#guard ((rig green red).repairColors shared).toOption == some (rig green red)
#guard (original.repairColors (shared ++ shared)).toOption == some (rig green red)

-- Successful repairs on the right do not appear in the remaining issues.
#guard errors original (rules [red] [red] [green] [red]) ==
  [.atPath 0 [1] (.rejected 2 (.palette [red])),.atPath 1 [2] (.rejected 2 (.palette [green]))]
#guard errors original [⟨0,[1],[.geometry 7,.color red],none⟩] ==
  [.atPath 0 [1] (.rejected 2 (.geometry 7)),.atPath 0 [1] (.rejected 2 (.color red))]
#guard errors original (shared ++ [⟨0,[1,9],[.color red],none⟩,⟨1,[],[],some [1]⟩]) ==
  [.atPath 0 [1,9] (.missingSlot 2 9),.atPath 1 [] (.unexpected 1 2 2)]
#guard errors (original.take 3) shared ==
  [.invalid (.missing 0 2 3),.invalid (.missing 1 1 3)]
#guard errors (original ++ original.drop 4) [] == [.invalid (.duplicate 4)]

-- Exhaust the nine assignments directly. The first palette for each light
-- breaks ties in total edit cost. Every listed swatch occurs in the domain.
private def colors := [black,red,green]
private def cost (a b : RGB) : Nat :=
  let sq := fun (x y : UInt8) => (x.toNat - y.toNat + (y.toNat - x.toNat)) ^ 2
  sq a.red b.red + sq a.green b.green + sq a.blue b.blue

private def brute (a b c d : List RGB) : Option Scene :=
  let pairs := colors.flatMap fun x => colors.map fun y => (x,y)
  let valid := pairs.filter fun (x,y) =>
    a.contains x && c.contains x && b.contains y && d.contains y
  let rank := fun (x,y) =>
    [cost black x + cost green y, a.idxOf x, b.idxOf y]
  let ranked := valid.mergeSort fun p q => rank p ≤ rank q
  ranked.head?.map fun (x,y) => rig x y

private def palettes := [[],[red],[green],[green,red],[red,green],[black,red],colors]
#guard palettes.all fun a => palettes.all fun b => palettes.all fun c => palettes.all fun d =>
  (original.repairColors (rules a b c d)).toOption == brute a b c d

end GamelibTest.SharedColors
