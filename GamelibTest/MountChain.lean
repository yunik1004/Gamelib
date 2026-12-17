import Gamelib.Presentation.Assembly.Chain

namespace GamelibTest.MountChain
open Gamelib

private def rig : Assembly String String String :=
  [⟨⟨"hero","","body"⟩,[⟨"hand","axe"⟩,⟨"back","cloak"⟩]⟩,
   ⟨⟨"axe","","iron"⟩,[⟨"socket","ruby"⟩]⟩,
   ⟨⟨"ruby","","red"⟩,[]⟩]

private def gear := [("hand","iron"),("socket","red")]
private def wrong := [("hand","silver"),("socket","red")]

-- A matching gem cannot compensate for the wrong weapon.
#guard (rig.resolve "hero" ["hand","socket"]).map Asset.content == some "red"
#guard rig.firstChainIssue? Asset.content "hero" "body" gear == none
#guard rig.index.firstChainIssue? Asset.content "hero" "body" wrong ==
  some (.mismatch 1 "silver" "iron")
#guard rig.firstChainIssue? Asset.id "hero" "hero" [("hand","axe"),("socket","opal")] ==
  some (.mismatch 2 "opal" "ruby")

-- Empty paths still check the root. Earlier mismatches take priority over missing links.
#guard rig.firstChainIssue? Asset.id "hero" "hero" [] == none
#guard rig.firstChainIssue? Asset.id "lost" "hero" [] == some (.broken 0 (.missingPart "lost"))
#guard rig.firstChainIssue? Asset.content "hero" "head" [("back","cloth")] ==
  some (.mismatch 0 "head" "body")
#guard rig.firstChainIssue? Asset.content "hero" "body" [("hand","wood"),("grip","red")] ==
  some (.mismatch 1 "wood" "iron")
#guard rig.firstChainIssue? Asset.content "hero" "body" [("hand","iron"),("grip","red")] ==
  some (.broken 2 (.missingSlot "axe" "grip"))
#guard rig.index.firstChainIssue? Asset.content "hero" "body" [("back","cloth")] ==
  some (.broken 1 (.missingPart "cloak"))

-- First-match lookup also applies to repeated slots and duplicate part IDs.
private def repeated : Assembly Nat Nat Nat :=
  [⟨⟨0,"",1⟩,[⟨0,0⟩,⟨0,9⟩]⟩,⟨⟨0,"",2⟩,[]⟩]

#guard repeated.firstChainIssue? Asset.content 0 1 [(0,1)] == none
#guard repeated.index.firstChainIssue? Asset.content 0 1
  (List.replicate 100000 (0,1) ++ [(0,2)]) == some (.mismatch 100001 2 1)

end GamelibTest.MountChain
