import Gamelib.Presentation.Assembly.Pairs
import Gamelib.Presentation.Selection.Preferences

namespace SelectionTest
open Gamelib

private abbrev Piece := Visual Nat Unit Bool
private abbrev Rule := VisualRule Nat Nat Unit Bool
private def catalog : List (Asset Nat Piece) :=
  [⟨0,"",⟨0,(),false⟩⟩,⟨1,"",⟨0,(),true⟩⟩,⟨2,"",⟨1,(),true⟩⟩]

private def plan : AssetPlan Nat Nat Piece :=
  .ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun s => [.geometry s] : Nat → List Rule)
    (fun s t => if s == 1 && t == 0 then [.same .color] else [])

#guard (plan.candidates 0).map Asset.id == [0,1]
#guard plan.viableIds [0,1] 0 == some [1]
#guard plan.viableIds [1,0] 0 == some [1]
#guard plan.viableIds [0] 0 == some [0,1]
#guard plan.viableIds [0,2] 0 == some []
#guard plan.viableIds [0] 2 == none
#guard plan.viableIds [0,0] 0 == none
#guard match plan.select [0,1] with
  | .selected bs => bs.map (fun b => (b.1,b.2.id)) == [(0,1),(1,2)]
  | _ => false
#guard match plan.select [0,2,1] with
  | .conflict core => core == [2]
  | _ => false
#guard match plan.select [0,0] with
  | .duplicateSlots => true
  | _ => false
#guard match plan.select [] with
  | .selected [] => true
  | _ => false

private def duplicate := {plan with catalog := catalog ++ [(⟨0,"",⟨1,(),true⟩⟩ : Asset Nat Piece)]}
#guard plan.canAssign []
#guard plan.canAssign [0,1]
#guard !(plan.canAssign [0,2])
#guard !(plan.canAssign [0,0])
#guard !(duplicate.canAssign [])
#guard duplicate.viableIds [0] 0 == none
#guard match duplicate.select [0,0] with
  | .duplicateIds => true
  | _ => false

-- Only the relation from slot 2 to slot 0 constrains this pair.
private def directed : AssetPlan Nat Nat Piece where
  catalog := catalog
  eligible _ _ := true
  relates s t a b := s != 2 || t != 0 || a.id > b.id

#guard directed.viableIds [0,2] 0 == some [0,1]
#guard directed.viableIds [2,0] 2 == some [1,2]
#guard directed.viableIds [2,0] 0 == some [0,1]

private def root : Asset Nat Piece := ⟨3,"root",⟨5,(),false⟩⟩
private def reserved := {root with id := 0}
private def shared : AssetPlan Nat Nat Piece := ⟨catalog,fun _ _ => true,fun _ _ _ _ => true⟩
#guard (shared.assemble reserved [2,0,1]).any fun parts =>
  parts.map (·.asset.id) == [0,1] && parts.issues.isEmpty &&
  (parts.resolve 0 []).any (·.intent == "root") &&
  [2,0,1].all (fun s => parts.child 0 s == some 1) && (parts.child 0 4).isNone
#guard (shared.assemble root []).any fun parts => parts.map (·.asset.id) == [3]
#guard (shared.assemble root [0,0]).isNone
#guard (duplicate.assemble reserved []).isNone
#guard ({shared with catalog := [reserved]}.assemble reserved [1]).isNone
#guard (plan.assemble root [0,1]).any fun parts =>
  (parts.audit VisualRule.accepts [⟨3,[0],[.id 1,.color true],some []⟩]).isEmpty &&
  (parts.auditPairs VisualRelation.accepts
    [⟨⟨3,[0]⟩,⟨3,[1]⟩,[.same .color,.different .id]⟩]).isEmpty

-- Enumerate the six permutations independently of candidate selection.
private def allSlots := [0,1,2]
private def permutations := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private def verify (mask : Nat) : Bool :=
  let eligible := fun (s i : Nat) => mask.testBit (3*s+i)
  let p : AssetPlan Nat Nat Piece :=
    ⟨catalog, fun s a => eligible s a.id, fun _ _ a b => a.id != b.id⟩
  let solutions := fun slots => permutations.filter fun ids =>
    (slots : List Nat).all fun s => eligible s ids[s]!
  let full := solutions allSlots
  let supported := allSlots.all fun s =>
    p.viableIds allSlots s == some (allSlots.filter fun i => full.any fun ids => ids[s]! == i)
  let mounted := match p.assemble root allSlots with
    | none => full.isEmpty
    | some parts =>
      parts.issues.isEmpty && parts.length == 4 && full.any fun ids =>
        allSlots.all fun s => (parts.resolve root.id [s]).map Asset.id == ids[s]?
  let weight := fun s : Nat => s + 1
  let price := fun (ids : List Nat) =>
    ((allSlots.filter fun s => ids[s]! != 0).map weight).sum
  let optimal := match p.prefer (fun _ a => a.id == 0) weight allSlots with
    | none => full.isEmpty
    | some (bs,ms,n) =>
      let ids := bs.map (fun b => b.2.id)
      full.contains ids && ms == allSlots.filter (fun s => ids[s]! != 0) &&
        n == price ids && full.all fun other => n ≤ price other
  optimal && mounted && supported && match p.select allSlots with
    | .selected bs =>
      bs.map Prod.fst == allSlots && full.contains (bs.map (fun b => b.2.id))
    | .conflict core =>
      full.isEmpty && !core.isEmpty && (solutions core).isEmpty &&
        core.all fun s => !(solutions (core.erase s)).isEmpty
    | _ => false

#guard (List.range 512).all verify

end SelectionTest
