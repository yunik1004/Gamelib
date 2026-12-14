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

end GamelibTest.Relations
