import Gamelib.Verification.Inspection.Evidence

namespace GamelibTest.Evidence
open Gamelib

private abbrev Row := AssetEvidence Nat Nat Bool
private def checks : Inspection Bool :=
  [⟨"ok",fun _ => true⟩,⟨"flag",id⟩,⟨"flag",id⟩]
private def empty : Inspection Bool := []

#guard empty.evidenceIssue? [] 1 3 == some (.missing 1 3)
#guard empty.evidenceIssue? [⟨1,3,false⟩] 1 3 == none
#guard empty.evidenceIssue? [⟨1,3,true⟩,⟨1,3,true⟩] 1 3 == some (.ambiguous 1 3 2)
#guard checks.evidenceIssue? [⟨1,7,true⟩,⟨1,2,false⟩,⟨1,7,false⟩] 1 3 ==
  some (.stale 1 3 [7,2,7])
#guard checks.evidenceIssue? [⟨1,3,false⟩] 1 3 ==
  some (.failed 1 3 [(1,"flag"),(2,"flag")])

-- Compare against a direct scan over every history through five entries.
private def reference (rows : List Row) : Option (Inspection.EvidenceIssue Nat Nat) := Id.run do
  let mut current := 0
  let mut good := false
  let mut versions := []
  for r in rows do
    if r.id == 1 then
      versions := versions ++ [r.revision]
      if r.revision == 3 then
        current := current + 1
        good := r.facts
  if versions.isEmpty then return some (.missing 1 3)
  if current == 0 then return some (.stale 1 3 versions)
  if current > 1 then return some (.ambiguous 1 3 current)
  if good then return none
  return some (.failed 1 3 [(1,"flag"),(2,"flag")])

private def histories (rows : List Row) (fuel : Nat) : Bool :=
  let expected := reference rows
  checks.evidenceIssue? rows 1 3 == expected &&
    (AssetEvidence.index rows).evidenceIssue? checks 1 3 == expected &&
    match fuel with
    | 0 => true
    | n+1 =>
      let samples : List Row := [⟨0,3,true⟩,⟨1,2,true⟩,⟨1,4,false⟩,⟨1,3,false⟩,⟨1,3,true⟩]
      samples.all fun r => histories (r :: rows) n

#guard histories [] 5

private def parts : Assembly Nat String Nat :=
  [⟨⟨0,"",0⟩,[⟨"hand",1⟩,⟨"hand",2⟩,⟨"back",3⟩]⟩,
   ⟨⟨1,"",3⟩,[⟨"tip",2⟩]⟩,⟨⟨2,"",3⟩,[]⟩]
private def hand : MountPath Nat String := ⟨0,["hand"]⟩
private def tip : MountPath Nat String := ⟨0,["hand","tip"]⟩
private def inspect (path : MountPath Nat String) :=
  parts.evidenceIssue? path Asset.content checks [⟨2,3,true⟩]

#guard inspect hand == some (.evidence hand (.missing 1 3))
#guard inspect tip == none
#guard inspect ⟨0,["back"]⟩ == some (.broken ⟨0,["back"]⟩ (.missingPart 3))
#guard inspect ⟨0,["hand","gem"]⟩ == some (.broken ⟨0,["hand","gem"]⟩ (.missingSlot 1 "gem"))
#guard inspect ⟨3,[]⟩ == some (.broken ⟨3,[]⟩ (.missingPart 3))
#guard parts.evidenceIssue? hand Asset.content checks [⟨1,3,true⟩,⟨1,3,false⟩] ==
  some (.evidence hand (.ambiguous 1 3 2))
#guard (parts.mapContent (fun _ n => n+1)).evidenceIssue? tip Asset.content checks [⟨2,3,true⟩] ==
  some (.evidence tip (.stale 2 4 [3]))

-- The facts types need no equality instances. A stale passing measurement
-- cannot mask a current failure.
private def image : ImageFacts := ⟨4,4,4,4,some ⟨1,1,2,2⟩,some ⟨0,0,255⟩,4⟩
private def raster : Inspection ImageFacts :=
  [ImageFacts.dimensions 4 4,ImageFacts.transparentMargin 1]
#guard parts.evidenceIssue? tip Asset.content raster [⟨2,3,image⟩] == none
#guard parts.evidenceIssue? tip Asset.content raster
    [⟨2,2,image⟩,⟨2,3,{image with opaqueCount := 5}⟩] ==
  some (.evidence tip (.failed 2 3 [(1,"expected transparent margin >= 1px")]))
private def mesh : Inspection MeshFacts :=
  [MeshFacts.budget 100 30,MeshFacts.component "blade" "steel"]
#guard parts.evidenceIssue? hand Asset.content mesh [⟨1,3,⟨100,[]⟩⟩] ==
  some (.evidence hand (.failed 1 3 [(1,"expected blade using steel")]))

-- Colliding keys must not mix revisions or asset IDs.
private def collisions : Bool :=
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let rows : List Row := [⟨1,3,false⟩,⟨1,4,true⟩,⟨2,3,true⟩,⟨2,3,false⟩,⟨2,1,true⟩]
  let idx := AssetEvidence.index rows
  [0,1,2].all fun key => [1,2,3,4].all fun rev =>
    idx.evidenceIssue? checks key rev == checks.evidenceIssue? rows key rev

#guard collisions

private def mounted : Bool :=
  let idx := parts.index
  let paths := [hand,tip,⟨0,["back"]⟩,⟨3,[]⟩,⟨0,["hand","gem"]⟩]
  let histories : List (List Row) :=
    [[],[⟨1,3,true⟩],[⟨2,3,false⟩],[⟨1,3,true⟩,⟨1,3,true⟩],[⟨2,1,true⟩,⟨2,2,false⟩]]
  histories.all fun rows =>
    let table := AssetEvidence.index rows
    paths.all fun path =>
      idx.evidenceIssue? path Asset.content checks table ==
        parts.evidenceIssue? path Asset.content checks rows

#guard mounted

-- Match a mesh to its image using distinct fact types and revisions.
private def paired : Bool :=
  letI : Hashable Nat := ⟨fun _ => 0⟩
  letI : Hashable String := ⟨fun _ => 0⟩
  let assets := parts.mapContent (fun i n => i + n)
  let idx := assets.index
  let rules : Inspection (MeshFacts × ImageFacts) :=
    [⟨"width", fun (m,i) => m.vertices == i.width⟩,
     ⟨"visible", fun (_,i) => i.visible > 0⟩,
     ⟨"width", fun (m,i) => m.vertices == i.width⟩]
  let compare := fun left right rowsA rowsB expected =>
    assets.pairEvidenceIssue? left right Asset.content rules rowsA rowsB == expected &&
      idx.pairEvidenceIssue? left right Asset.content rules
        (AssetEvidence.index rowsA) (AssetEvidence.index rowsB) == expected
  let a : AssetEvidence Nat Nat MeshFacts := ⟨1,4,⟨4,[]⟩⟩
  let b : AssetEvidence Nat Nat ImageFacts := ⟨2,5,image⟩
  let broken : MountPath Nat String := ⟨0,["back"]⟩
  compare hand tip [a] [b] none &&
    compare hand hand [a] [⟨1,4,image⟩] none &&
    compare broken broken [] [] (some (.left (.broken broken (.missingPart 3)))) &&
    compare hand broken [] [] (some (.left (.evidence hand (.missing 1 4)))) &&
    compare hand broken [a] [] (some (.right (.broken broken (.missingPart 3)))) &&
    compare hand tip [⟨1,3,a.facts⟩,⟨1,2,a.facts⟩] [b,b]
      (some (.left (.evidence hand (.stale 1 4 [3,2])))) &&
    compare hand tip [a,a] [] (some (.left (.evidence hand (.ambiguous 1 4 2)))) &&
    compare hand tip [a] [⟨1,5,image⟩] (some (.right (.evidence tip (.missing 2 5)))) &&
    compare hand tip [a] [⟨2,4,image⟩] (some (.right (.evidence tip (.stale 2 5 [4])))) &&
    compare hand tip [a] [b,b] (some (.right (.evidence tip (.ambiguous 2 5 2)))) &&
    compare hand tip [a] [⟨2,4,image⟩,⟨2,5,{image with width := 5}⟩]
      (some (.failed hand tip (1,4) (2,5) [(0,"width"),(2,"width")]))

#guard paired

-- Repeated ambiguity queries use the stored count. Many revisions share one ID.
private def large (n : Nat) : Bool :=
  let ids := List.range n
  let rows : List Row := ids.flatMap fun i => [⟨i,0,true⟩,⟨n,i,true⟩,⟨n+1,0,false⟩]
  let idx := AssetEvidence.index rows
  idx.evidenceIssue? checks n n == some (.stale n n ids) &&
  idx.evidenceIssue? checks (n+1) 1 == some (.stale (n+1) 1 (List.replicate n 0)) &&
  ids.all fun i =>
    (idx.evidenceIssue? checks i 0).isNone &&
    (idx.evidenceIssue? checks n i).isNone &&
    idx.evidenceIssue? checks (n+1) 0 == some (.ambiguous (n+1) 0 n) &&
    idx.evidenceIssue? checks (n+2+i) 0 == some (.missing (n+2+i) 0) &&
    match idx.evidenceIssue? checks n (n+i) with
    | some (.stale key revision history) =>
      key == n && revision == n+i && history.head? == some 0
    | _ => false

#guard large 20000

end GamelibTest.Evidence
