import Gamelib.Verification.Mounts.Appearance

namespace GamelibTest.MountAppearance
open Gamelib

private abbrev Look := Visual Nat Nat RGB
private abbrev Rule := VisualRule Nat Nat Nat RGB
private def blue : RGB := ⟨0,75,255⟩
private def green : RGB := ⟨0,255,0⟩
private def room : Assembly Nat Nat Look :=
  [⟨⟨0,"",⟨0,0,green⟩⟩,[⟨1,1⟩,⟨2,2⟩,⟨3,9⟩,⟨2,9⟩]⟩,
   ⟨⟨1,"",⟨1,2,blue⟩⟩,[⟨0,0⟩]⟩,⟨⟨2,"",⟨1,2,green⟩⟩,[]⟩]

private def left : MountPath Nat Nat := ⟨0,[1]⟩
private def right : MountPath Nat Nat := ⟨0,[2]⟩
private def checks : List Rule := [.geometry 1,.material 2,.palette [blue],.id 1]
#guard room.firstAppearanceIssue? left checks == none
#guard room.firstAppearanceIssue? ⟨0,[]⟩ [.id 0] == none
#guard room.firstAppearanceIssue? ⟨0,[1,0,1]⟩ checks == none
#guard room.firstAppearanceIssue? right checks == some (.rejected right 2 2 (.palette green [blue]))
#guard room.firstAppearanceIssue? ⟨9,[]⟩ [] == some (.broken ⟨9,[]⟩ (.missingPart 9))
#guard room.firstAppearanceIssue? ⟨0,[3]⟩ [.color blue] == some (.broken ⟨0,[3]⟩ (.missingPart 9))
#guard room.firstAppearanceIssue? ⟨0,[1,7,2]⟩ [] ==
  some (.broken ⟨0,[1,7,2]⟩ (.missingSlot 1 7))
#guard room.firstAppearanceIssue? right (List.replicate 100000 (.id 2) ++ [.color blue]) ==
  some (.rejected right 2 100000 (.color green blue))

private def game : System Nat Bool Unit where
  initial := 0
  step s key := match s,key with
    | 0,false => some ⟨1,[]⟩
    | 1,true => some ⟨2,[]⟩
    | 1,false => some ⟨3,[]⟩
    | _,_ => none

private def location (s : Nat) := if s == 3 then ⟨0,[4]⟩ else if s == 0 then left else right
private def rules (s : Nat) : List Rule := [.geometry 1,.color (if s == 1 then green else blue)]
private def find := Assembly.findAppearanceIssue (fun _ => room) location rules game
#guard find [true,false] 1 == .cutoff
#guard find [true,false] 2 == .found [false,true] 2 (.rejected right 2 1 (.color green blue))
#guard find [false,true] 2 == .found [false,false] 3 (.broken ⟨0,[4]⟩ (.missingSlot 0 4))
#guard find [true] 4 == .unreachable
#guard Assembly.findAppearanceIssue (fun _ => room) (fun _ => right) rules game [] 0 ==
  .found [] 0 (.rejected right 2 1 (.color green blue))
#guard Assembly.findAppearanceIssue (fun _ => room) (fun _ => left) (fun _ => checks)
  game [false,true] 4 == .unreachable

end GamelibTest.MountAppearance
