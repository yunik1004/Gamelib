import Gamelib.Presentation.Selection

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

private def plain : AssetPlan Nat Nat Piece := ⟨catalog,fun _ _ => true,fun _ _ _ _ => true⟩
private def req : Nat → AssetPlan.Requirement Nat Nat Piece
  | 0 => .atSlot 0 (VisualRule.accepts (.color false))
  | 1 => .atSlot 1 (VisualRule.accepts (.color true))
  | 2 => .between 1 0 (VisualRelation.accepts (.same .color))
  | 3 => .between 0 1 (fun a b => a.id < b.id)
  | 4 => .atSlot 0 (fun a => a.id == 2)
  | 5 => .between 1 0 (fun a b => a.id < b.id)
  | 6 => .between 1 1 (fun _ _ => true)
  | n => .atSlot n (fun _ => true)

#guard match plain.diagnose req [0,1] [0,1,2,2] with
  | .conflict core => core == [0,1,2]
  | _ => false
#guard match plain.diagnose req [0,1] [0,4] with
  | .conflict core => core == [0,4]
  | _ => false
#guard match plain.diagnose req [0,1] [6,7] with
  | .invalid 6 => true
  | _ => false
#guard match plan.diagnose req [0,2] [7] with
  | .invalid 7 => true
  | _ => false
#guard match plan.diagnose req [0,2] [0] with
  | .impossible => true
  | _ => false
#guard match plain.diagnose req [0,0] [7] with
  | .duplicateSlots => true
  | _ => false
#guard match {plain with catalog := catalog ++ catalog}.diagnose req [0,0] [7] with
  | .duplicateIds => true
  | _ => false

private def accepts (a b r : Nat) : Bool :=
  match r with
  | 0 => a == 0
  | 1 => b != 0
  | 2 => (a == 0) == (b == 0)
  | 3 => a < b
  | 4 => a == 2
  | _ => b < a

-- Check both slot orders against every pair of catalog IDs, including repeated IDs.
private def verifyRequests (mask : Nat) (slots : List Nat) : Bool :=
  let requests := (List.range 6).filter mask.testBit
  let possible := fun rs => (List.range 3).any fun a =>
    (List.range 3).any fun b => (rs : List Nat).all (accepts a b)
  match plain.diagnose req slots requests with
  | .selected bs =>
    let ids := fun s => (bs.find? (·.1 == s)).map (·.2.id) |>.getD 3
    bs.map Prod.fst == slots && ids 0 < 3 && ids 1 < 3 &&
      requests.all (accepts (ids 0) (ids 1))
  | .conflict core =>
    !possible requests && !possible core && core.all fun r =>
      requests.contains r && possible (core.erase r)
  | _ => false

#guard (List.range 64).all fun n => verifyRequests n [0,1] && verifyRequests n [1,0]

private def weight (r : Nat) : Nat := (r+1) % 5

#guard (plain.repair req weight [0,1] [0,1,2] []).isNone
#guard (plain.repair req weight [0,1] [] [6]).isNone
#guard (plain.repair req weight [0,1] [7] []).isNone
#guard (plain.repair req weight [0,0] [] []).isNone
#guard ({plain with catalog := catalog ++ catalog}.repair req weight [0,1] [] []).isNone
#guard (plain.repair req weight [0,1] [0,1] [2,4,2]).map Prod.snd == some ([2,4,2],6)
#guard (plain.repair req (fun _ => 1) [0,1] [] [3,5]).map Prod.snd == some ([5],1)
#guard (plain.repair req (fun _ => 1) [0,1] [] [5,3]).map Prod.snd == some ([3],1)
#guard (plain.repair req weight [] [] []).map Prod.snd == some ([],0)

private def verifyRepair (hard soft : Nat) (slots : List Nat) : Bool :=
  let required := (List.range 6).filter hard.testBit
  let prefs := (List.range 6).filter soft.testBit
  let valid := fun a b => required.all (accepts a b)
  let missed := fun a b => prefs.filter fun r => !accepts a b r
  let penalty := fun a b => ((missed a b).map weight).sum
  let everyPair := fun (p : Nat → Nat → Bool) =>
    (List.range 3).all fun a => (List.range 3).all fun b => p a b
  match plain.repair req weight slots required prefs with
  | none => everyPair fun a b => !valid a b
  | some (bs,unmet,total) =>
    let ids := fun s => (bs.find? (·.1 == s)).map (·.2.id) |>.getD 3
    bs.map Prod.fst == slots && ids 0 < 3 && ids 1 < 3 &&
      valid (ids 0) (ids 1) && unmet == missed (ids 0) (ids 1) &&
      total == penalty (ids 0) (ids 1) &&
      everyPair fun a b => !valid a b || total ≤ penalty a b

example : ((List.range 64).all fun h => (List.range 64).all fun s =>
    verifyRepair h s [0,1] && verifyRepair h s [1,0]) = true := by native_decide

end SelectionTest
