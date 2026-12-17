import Gamelib.Presentation.RGB
import Gamelib.Logic.Basic
import Gamelib.Presentation.Assembly

namespace GamelibTest.Relations
open Gamelib

inductive Tag where
  | actor | accessory | blue

private def parts (ids : List Nat) : Graph Nat Tag Unit where
  nodes := ids
  has i t := match t with
    | .actor => i == 0
    | .accessory => i != 0
    | .blue => i == 1
  link i _ j := i == 0 && j != 0

private def pair : LinkRule Tag Unit :=
  ⟨.has .actor,⟨1,1,by decide⟩,(),⟨2,2,by decide⟩,.has .accessory⟩
private def blue := {pair with target := Rule.both (.has .accessory) (.has .blue)}
private def g := parts [0,1,2]
#guard violations g (requires blue.source () blue.target) == []
#guard !g.accepts blue
#guard g.wrongTargets blue 0 == [2]
#guard g.accepts pair
#guard !(parts [0,1,1]).accepts pair
#guard !(parts [1,2]).accepts pair
#guard (parts [0,1]).wrongCounts pair == [0]
#guard (parts [0,1,2,3]).wrongCounts pair == [0]

private def model : Assembly Nat Nat Nat :=
  [⟨⟨0,"base",0⟩,[⟨1,2⟩]⟩,⟨⟨2,"trim",7⟩,[]⟩]
private def tone : Check Nat := ⟨"blue", (· == 7)⟩
#guard (model.mount 0 [1] tone).any (·.asset.id == 2)
#guard (model.mount 0 [] tone).isNone
#guard (model.mount 0 [2] tone).isNone
private def ambiguous : Assembly Nat Nat Nat := model ++ [⟨⟨2,"copy",4⟩,[]⟩]
#guard ambiguous.needs 0 [1] tone.test
#guard (ambiguous.mount 0 [1] tone).isNone
private def cyclic : Assembly Nat Nat Nat := model ++ [⟨⟨4,"loop",0⟩,[⟨1,4⟩]⟩]
#guard (cyclic.mount 0 [1] tone).isNone

private def same (n : Nat) (a : Asset Nat Nat) := n == a.content
private def required : List (MountSpec Nat Nat Nat) :=
  [⟨0,[],[0],some [1]⟩,⟨0,[1],[7],some []⟩]

#guard model.audit same required == []
#guard ambiguous.audit same required == [.invalid (.duplicate 2)]
#guard cyclic.audit same [] == [.invalid (.cycle [4,4])]
#guard model.audit same [⟨9,[1],[7],none⟩,⟨0,[1,4,2],[],none⟩] ==
  [.atPath 9 [1] (.missingPart 9),.atPath 0 [1,4,2] (.missingSlot 2 4)]
#guard model.audit same [⟨0,[],[3,4],some []⟩] ==
  [.atPath 0 [] (.rejected 0 3),.atPath 0 [] (.rejected 0 4),
   .atPath 0 [] (.unexpected 0 1 2)]
#guard model.audit same [⟨0,[],[],some [1,3]⟩] == []
#guard model.audit same [⟨0,[],[],none⟩] == []
#guard model.audit same [⟨9,[],[],none⟩] == [.atPath 9 [] (.missingPart 9)]

private def navy : RGB := ⟨0,32,70⟩
private def gold : RGB := ⟨255,192,0⟩
private abbrev Look := VisualRule Nat Nat Nat RGB
private def outfit : Assembly Nat Nat (Visual Nat Nat RGB) :=
  [⟨⟨0,"avatar",⟨0,0,navy⟩⟩,[⟨0,1⟩,⟨1,2⟩]⟩,
   ⟨⟨1,"coat",⟨1,1,navy⟩⟩,[⟨2,3⟩]⟩,⟨⟨2,"bag",⟨2,2,gold⟩⟩,[⟨2,3⟩]⟩,
   ⟨⟨3,"clasp",⟨3,2,gold⟩⟩,[]⟩]

-- Matching attributes on another part cannot satisfy a requirement here.
private def coat : MountSpec Nat Nat Look :=
  ⟨0,[0],[.id 1,.geometry 1,.material 1,.color navy,.palette [navy,gold]],some [2]⟩
#guard outfit.audit VisualRule.accepts [coat] == []
#guard outfit.audit VisualRule.accepts
    [{coat with rules := [.id 2,.geometry 2,.material 2,.color gold,.palette []]}] ==
  [.atPath 0 [0] (.rejected 1 (.id 2)),.atPath 0 [0] (.rejected 1 (.geometry 2)),
   .atPath 0 [0] (.rejected 1 (.material 2)),.atPath 0 [0] (.rejected 1 (.color gold)),
   .atPath 0 [0] (.rejected 1 (.palette []))]
-- A shared part retains both paths in the report.
#guard outfit.audit VisualRule.accepts
    [{coat with path := [0,2], rules := [.color navy]},
     {coat with path := [1,2], rules := [.color navy]}] ==
  [.atPath 0 [0,2] (.rejected 3 (.color navy)),.atPath 0 [1,2] (.rejected 3 (.color navy))]

private def left : MountPath Nat Nat := ⟨0,[0]⟩
private def right : MountPath Nat Nat := ⟨0,[1]⟩
private def claspL : MountPath Nat Nat := ⟨0,[0,2]⟩
private def claspR : MountPath Nat Nat := ⟨0,[1,2]⟩
private def compareLooks := outfit.auditPairs VisualRelation.accepts

#guard compareLooks [⟨left,right,[.different .id,.different .color]⟩,
    ⟨right,claspR,[.same .color,.same .material,.different .geometry]⟩] == []
#guard compareLooks [⟨claspL,claspR,[.same .geometry,.different .id]⟩] ==
  [.rejected claspL claspR 3 3 (.different .id)]
#guard compareLooks [⟨left,right,[.same .material,.same .color]⟩] ==
  [.rejected left right 1 2 (.same .material),.rejected left right 1 2 (.same .color)]
#guard compareLooks [⟨⟨1,[2]⟩,⟨2,[2]⟩,[.same .id]⟩] == []

private def missing : MountPath Nat Nat := ⟨9,[]⟩
#guard compareLooks [⟨missing,right,[]⟩,⟨left,missing,[]⟩,⟨missing,missing,[.same .id]⟩] ==
  [.missingLeft missing right,.missingRight left missing,
   .missingLeft missing missing,.missingRight missing missing]
#guard compareLooks (MountPair.allPairs [.different .id] [left,right,claspL,claspR]) ==
  [.rejected claspL claspR 3 3 (.different .id)]
#guard compareLooks (MountPair.allPairs [.different .color] [left,left,left]) ==
  List.replicate 3 (.rejected left left 1 1 (.different .color))
#guard compareLooks (MountPair.allPairs [.same .id] [missing]) == []

private def increasing (gap : Nat) (a b : Asset Nat Nat) : Bool := a.content + gap ≤ b.content
private def base : MountPath Nat Nat := ⟨0,[]⟩
private def trim : MountPath Nat Nat := ⟨0,[1]⟩
#guard model.auditPairs increasing (MountPair.allPairs [7] [base,trim]) == []
#guard model.auditPairs increasing (MountPair.allPairs [7] [trim,base]) ==
  [.rejected trim base 2 0 7]
#guard ambiguous.auditPairs increasing [⟨missing,trim,[7]⟩] == [.invalid (.duplicate 2)]
#guard cyclic.auditPairs increasing [] == [.invalid (.cycle [4,4])]

end GamelibTest.Relations
