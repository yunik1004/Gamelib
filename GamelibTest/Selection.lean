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

private def quota (unit : MountUnit) (n : Nat) : MountQuota Nat Nat Rule where
  paths := allSlots.map fun s => ⟨root.id,[s]⟩
  rules := [.color true]
  count := ⟨n,n,Nat.le_refl n⟩
  unit := unit

private def meets (qs : List (MountQuota Nat Nat Rule)) (parts : Assembly Nat Nat Piece) :=
  (parts.auditQuotas VisualRule.accepts qs).isEmpty

-- Every first-row choice allows every suffix. Only later choices can meet
-- both the slot count and the distinct ID count.
#guard (shared.assembleWhere root allSlots (meets [quota .path 3,quota .asset 2])).any fun parts =>
  (allSlots.map fun s => (parts.resolve root.id [s]).map Asset.id) == [some 1,some 1,some 2]
#guard (shared.assembleWhere root allSlots (meets [quota .asset 3])).isNone
#guard (shared.assembleWhere root [1,1] (fun _ => true)).isNone
#guard ({shared with catalog := catalog ++ catalog}.assembleWhere root [] (fun _ => true)).isNone
#guard (shared.assembleWhere root [] (meets [quota .path 0])).isSome
#guard (shared.assembleWhere root [] (meets [quota .path 1])).isNone
#guard (shared.assembleWhere reserved [0] (fun parts =>
  (parts.resolve reserved.id [0]).any (·.id == reserved.id))).isNone

private def tinted (n : Nat) : Assignment.CountRule (Nat × Asset Nat Piece) :=
  ⟨fun b => b.2.content.color,⟨n,n,Nat.le_refl n⟩⟩

#guard (shared.assembleCounted root allSlots [tinted 3] (meets [quota .asset 2])).any fun parts =>
  (allSlots.map fun s => (parts.resolve root.id [s]).map Asset.id) == [some 1,some 1,some 2]
#guard (shared.assembleCounted root [] [tinted 0]).isSome
#guard (shared.assembleCounted root [] [tinted 1]).isNone
#guard (shared.assembleCounted root [0,0] [tinted 1]).isNone
#guard (shared.assembleCounted reserved [0] [tinted 0]).isNone
#guard ({shared with catalog := catalog ++ catalog}.assembleCounted root [] []).isNone
#guard (shared.assembleCounted root allSlots [tinted 1,tinted 2]).isNone

-- The first catalog entry cannot meet the lower bound at any position.
#guard (shared.assembleCounted root (List.range 64) [tinted 64]).any fun parts =>
  (List.range 64).all fun s => (parts.resolve root.id [s]).any (·.id == 1)

-- Forced matches in the last two rows already exceed the cap.
#guard (Assignment.solveCounted (fun _ _ => true)
  (List.replicate 64 [false,true] ++ [[true],[true]]) [⟨id,⟨0,1,by decide⟩⟩]).isNone

-- Compare all 27 ordered triples against a directed constraint and a quota.
private def verifyQuota (mask n : Nat) :=
  let eligible := fun (slot i : Nat) => mask.testBit (3*slot+i)
  let p : AssetPlan Nat Nat Piece :=
    ⟨catalog,fun s a => eligible s a.id,
      fun s t a b => s != 2 || t != 0 || a.id > b.id⟩
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let expected := triples.find? fun ids =>
    ids[2]! > ids[0]! && ids.countP (· != 0) == n &&
      allSlots.all fun s => eligible s ids[s]!
  let chosen := p.assembleWhere root allSlots (meets [quota .path n])
  let pruned := p.assembleCounted root allSlots [tinted n]
  let ids := fun (parts : Assembly Nat Nat Piece) =>
    allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
  chosen.map ids == expected && pruned.map ids == expected

example : ((List.range 512).all fun mask => (List.range 4).all (verifyQuota mask)) = true := by
  native_decide

#guard {shared with catalog := catalog ++ catalog}.diagnoseCounts root [0,0] tinted []
  matches .duplicateIds
#guard shared.diagnoseCounts root [0,0] tinted [] matches .duplicateSlots
#guard plan.diagnoseCounts root [2] tinted [1] matches .impossible
#guard shared.diagnoseCounts root [] tinted [1] (fun _ => false) matches .impossible
#guard shared.diagnoseCounts root [] tinted [] matches .assembled _
#guard shared.diagnoseCounts root allSlots tinted [1,1,2] matches .conflict [1,2]
#guard shared.diagnoseCounts root allSlots tinted [1,2] (meets [quota .asset 2])
  matches .conflict [1]

-- Each label requires either zero or one copy of a specific asset.
private def copies (label : Nat) : Assignment.CountRule (Nat × Asset Nat Piece) :=
  ⟨fun b => b.2.id == label / 2,⟨label % 2,label % 2,Nat.le_refl _⟩⟩

private def checkDiagnosis (mask : Nat) : Bool :=
  let labels := (List.range 6).filter mask.testBit
  let satisfies := fun (rs ids : List Nat) => rs.all fun r => ids.count (r / 2) == r % 2
  let possible := fun rs => allSlots.any fun a => allSlots.any fun b =>
    allSlots.any fun c => satisfies rs [a,b,c]
  match shared.diagnoseCounts root allSlots copies labels with
  | .assembled parts =>
    let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
    ids.length == 3 && satisfies labels ids && possible labels
  | .conflict core =>
    !core.isEmpty && decide (core.Sublist labels) && !possible labels && !possible core &&
      (List.range core.length).all fun i => possible (core.eraseIdx i)
  | _ => false

example : (List.range 64).all checkDiagnosis = true := by native_decide

#guard (shared.repairCounts root [0,0] tinted id [] []).isNone
#guard ({shared with catalog := catalog ++ catalog}.repairCounts root [] tinted id [] []).isNone
#guard (shared.repairCounts root [] tinted id [1] []).isNone
#guard (shared.repairCounts root [] tinted id [] [] (fun _ => false)).isNone
#guard (shared.repairCounts root [] tinted id [] [2,1,2]).any fun (_,unmet,total) =>
  unmet == [2,1,2] && total == 5
#guard (shared.repairCounts root allSlots tinted id [] [0,1,3]
  (meets [quota .asset 2])).any fun (parts,unmet,total) =>
    meets [quota .path 3] parts && unmet == [0,1] && total == 1
#guard (shared.repairCounts root allSlots tinted id [1] [3]).any fun (parts,unmet,total) =>
  meets [quota .path 1] parts && unmet == [3] && total == 3

-- Assign each label one of three roles and compare against all 27 triples.
private def verifyCountRepair (code : Nat) : Bool :=
  let group := fun n => (List.range 6).filter fun r => code / 3^r % 3 == n
  let required := group 1
  let prefs := group 2
  let cost := fun r : Nat => r % 4
  let missed := fun (rs ids : List Nat) => rs.filter fun r => ids.count (r / 2) != r % 2
  let passes := fun (ids : List Nat) => ids[0]? != some 0 && (missed required ids).isEmpty
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let valid := triples.filter passes
  let finalCheck := fun (parts : Assembly Nat Nat Piece) =>
    (parts.resolve root.id [0]).any (·.id != 0)
  match shared.repairCounts root allSlots copies cost required prefs finalCheck with
  | none => valid.isEmpty
  | some (parts,unmet,total) =>
    let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
    valid.contains ids && unmet == missed prefs ids && total == (unmet.map cost).sum &&
      valid.all fun other => total ≤ ((missed prefs other).map cost).sum

example : (List.range 729).all verifyCountRepair = true := by native_decide

#guard (shared.balanceCounts root [] [] [⟨tinted 5,7,1⟩]).map Prod.snd == some 35
#guard (shared.balanceCounts root allSlots [tinted 3] [⟨tinted 1,7,2⟩]).map Prod.snd == some 4
#guard (shared.balanceCounts root [0,0] [] []).isNone
#guard ({shared with catalog := catalog ++ catalog}.balanceCounts root [] [] []).isNone
#guard (shared.balanceCounts root [] [tinted 1] []).isNone
#guard (shared.balanceCounts root [] [] [] (fun _ => false)).isNone

-- Each row forces a hit. The first solution reaches the lower bound of 128.
#guard (Assignment.balanceCounts (fun _ _ : Nat => true) (List.replicate 64 [1,2]) []
  [⟨⟨(· > 0),⟨0,0,by decide⟩⟩,0,2⟩]).map Prod.snd == some 128

private def verifyBalance (mask n : Nat) :=
  let eligible := fun (slot i : Nat) => mask.testBit (3*slot+i)
  let p : AssetPlan Nat Nat Piece :=
    ⟨catalog,fun s a => eligible s a.id,
      fun s t a b => s != 2 || t != 0 || a.id ≥ b.id⟩
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let cost := fun (ids : List Nat) =>
    let k := ids.countP (· != 0)
    3 * (n - k) + 5 * (k - n) + 2 * (1 - ids.count 2) + 4 * (ids.count 2 - 2)
  let valid := triples.filter fun ids =>
    ids[2]! ≥ ids[0]! && ids[1]! != 2 && ids.count 1 ≤ 1 &&
      allSlots.all fun s => eligible s ids[s]!
  let expected := (valid.mergeSort (fun a b => cost a ≤ cost b)).head?.map fun ids =>
    (ids,cost ids)
  let chosen := p.balanceCounts root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩]
    [⟨tinted n,3,5⟩,⟨⟨fun b => b.2.id == 2,⟨1,2,by decide⟩⟩,2,4⟩]
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  -- Resource 3 is shared by all candidates. Resource 0 also appears
  -- on candidate 2, and candidate 1 lists its own key twice.
  let load := fun (ids : List Nat) =>
    4 + (if ids.contains 0 || ids.contains 2 then 1 else 0) +
      (if ids.contains 1 then 2 else 0) + (if ids.contains 2 then 3 else 0)
  let mixed := fun (ids : List Nat) =>
    cost ids + (ids.zipIdx.map fun (i,s) => (s+1) * (2-i)).sum + load ids
  let target := (valid.mergeSort (fun a b => mixed a ≤ mixed b)).head?.map fun ids =>
    (ids,mixed ids)
  let price : Assignment.Objective (Nat × Asset Nat Piece) :=
    (.additive fun b => (b.1+1) * (2-b.2.id) : Assignment.Objective (Nat × Asset Nat Piece))
      |>.add (.shared (fun b => [3,b.2.id,b.2.id % 2]) (· + 1))
      |>.add (.counts [⟨tinted n,3,5⟩,⟨⟨fun b => b.2.id == 2,⟨1,2,by decide⟩⟩,2,4⟩])
  let actual := p.minimizeWith root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] price
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  let read := fun pair : Assembly Nat Nat Piece × Nat =>
    let (parts,total) := pair
    (allSlots.filterMap (fun s => (parts.resolve root.id [s]).map Asset.id),total)
  let limits : List (Assignment.Limit (Nat × Asset Nat Piece)) :=
    [⟨.shared (fun b => [3,b.2.id,b.2.id % 2]) (· + 1),7+n⟩,
     ⟨.additive (fun b => b.2.id),5-n⟩]
  let capped := p.minimizeWithin root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  let inside := valid.filter fun ids => load ids ≤ 7+n && ids.sum ≤ 5-n
  let optimum := (inside.mergeSort (fun a b => mixed a ≤ mixed b)).head?.map fun ids =>
    (ids,mixed ids)
  chosen.map read == expected && actual.map read == target && capped.map read == optimum

#guard (Assignment.minimizeWith (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  (.additive id)).map Prod.snd == some 128

example : ((List.range 512).all fun mask => (List.range 4).all (verifyBalance mask)) = true := by
  native_decide

private def uses (i : Nat) := if i < 2 then [0,0] else [0,1,i]

#guard Assignment.sharedKeys uses [3,2,3,0] == [0,1,3,2]
#guard Assignment.forcedKeys uses [[0,1],[2,3],[3,2]] == [0,1]
#guard Assignment.forcedKeys uses [[],[2],[0]] == [0,1,2]
#guard (Assignment.Objective.shared uses (· + 1)).score [2,3,2] == 10
#guard (Assignment.Objective.shared uses (· + 1)).bound [2] [[2,3],[3,2]] == 6
#guard (Assignment.minimizeWith (fun _ _ : Nat => true) [[]] []
  (.shared uses id)).isNone
#guard Assignment.minimizeWith (fun _ _ : Nat => true) [] []
  (.shared uses id) == some ([],0)

private def exactKeys (n : Nat) := Assignment.Limit.distinct uses ⟨n,n,Nat.le_refl n⟩

#guard (exactKeys 0).measure.score [] == 0
#guard (exactKeys 1).measure.score [0,1] == 0
#guard (exactKeys 3).measure.bound [2] [[2,3]] == 0
#guard (exactKeys 2).measure.bound [2] [[2,3]] == 1
#guard (exactKeys 4).measure.bound [2] [[0,1]] == 1
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) [[2,3],[2,3]] []
  [exactKeys 4] (.additive id)) == some ([2,3],5)
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) (List.replicate 64 [0,1]) []
  [exactKeys 2] (.additive id)).isNone
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  [exactKeys 1] (.additive id)).isNone

-- Every row offers two different keys but can contribute only one of them.
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true)
  ((List.range 64).map fun i => [2*i,2*i+1]) []
  [.distinct (fun i => [i]) ⟨65,65,by decide⟩] (.additive id)).isNone
#guard (exactKeys 4).measure.bound [] [[2,3]] == 1
#guard (exactKeys 4).measure.bound [] [[2,3],[2,3]] == 0

-- Without the resource forced by the last row, every earlier branch looks cheaper.
#guard (Assignment.minimizeWith (fun _ _ : Nat => true)
  (List.replicate 63 [0,1] ++ [[2,3]]) []
  (.shared uses (fun k => if k < 2 then 1 else 0))).map Prod.snd == some 2

-- A cap may rule out a branch before any incumbent solution exists.
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  [⟨.additive id,127⟩] (.ofScore List.length)).isNone
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) [[2,3]] []
  [⟨.additive id,2⟩] (.ofScore List.length)) == some ([2],1)
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) [[2,3]] []
  [⟨.ofScore List.length,0⟩] (.additive id)).isNone
#guard (shared.minimizeWithin root [0,0] [] [] (.ofScore List.length)).isNone

private def cap (label : Nat) : Assignment.Limit (Nat × Asset Nat Piece) :=
  ⟨.additive (fun b => if b.2.id == label / 2 then 1 else 0),label % 2⟩

#guard shared.diagnoseLimits root [0,0] [] cap [] matches .duplicateSlots
#guard ({shared with catalog := catalog ++ catalog}).diagnoseLimits root [0,0] [] cap []
  matches .duplicateIds
#guard shared.diagnoseLimits root allSlots [tinted 4] cap [0] matches .impossible
#guard shared.diagnoseLimits root allSlots [] cap [0] (fun _ => false) matches .impossible
#guard shared.diagnoseLimits root allSlots [] cap [0,2,4,4] matches .conflict [0,2,4]
#guard shared.diagnoseLimits root [] [] cap [0,2,4] matches .assembled _

-- The six labels cap each ID at zero or one occurrence. Keep a fixed
-- count and final check while comparing every subset against all triples.
private def verifyLimits (mask n : Nat) :=
  let labels := (List.range 6).filter mask.testBit
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let valid := fun (ids rs : List Nat) =>
    ids.length == 3 && ids[0]? != some 2 && ids.countP (· != 0) == n &&
      rs.all fun r => ids.count (r/2) ≤ r%2
  let possible := fun rs => triples.any fun ids => valid ids rs
  match shared.diagnoseLimits root allSlots [tinted n] cap labels
      (fun parts => (parts.resolve root.id [0]).any (·.id != 2)) with
  | .assembled parts =>
    valid (allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id) labels
  | .impossible => !possible []
  | .conflict core =>
    !core.isEmpty && decide (core.Sublist labels) && !possible labels && !possible core &&
      (List.range core.length).all fun i => possible (core.eraseIdx i)
  | _ => false

example : ((List.range 64).all fun mask => (List.range 5).all (verifyLimits mask)) = true := by
  native_decide

#guard (shared.repairLimits root [0,0] [] cap id [] []).isNone
#guard (shared.repairLimits root allSlots [] cap id [0,2,4] []).isNone
#guard (shared.repairLimits root allSlots [] cap id [] [] (fun _ => false)).isNone
#guard (shared.repairLimits root allSlots [tinted 0] cap id [] [1,0,1]).any
  fun (_,changes,total) => changes == [(1,2),(0,3),(1,2)] && total == 4

-- Assign each of six limits to the fixed, flexible or omitted group.
private def verifyIncreases (code : Nat) :=
  let group := fun n => (List.range 6).filter fun r => code / 3^r % 3 == n
  let fixed := group 1
  let flexible := group 2
  let price := fun r : Nat => r % 4
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let valid := fun (ids : List Nat) =>
    ids.length == 3 && ids.count 0 == 1 && ids[0]? != some 2 &&
      fixed.all fun r => ids.count (r/2) ≤ r%2
  let changes := fun (ids : List Nat) =>
    (flexible.map fun r => (r,ids.count (r/2) - r%2)).filter fun x => x.2 > 0
  let score := fun ids => ((changes ids).map fun x => price x.1 * x.2).sum
  let options := triples.filter valid
  let charge := fun r : Nat =>
    if r % 2 == 0 then (Charge.fixed 1).add (.blocks 2 3)
    else Charge.tiered [(1,0)] 5
  let bill := fun ids => ((changes ids).map fun (r,n) =>
    if r % 2 == 0 then (if n ≤ 2 then 4 else 7) else (n-1)*5).sum
  let adjusted := match shared.repairLimitsWith root allSlots [tinted 2] cap charge fixed flexible
      (fun parts => (parts.resolve root.id [0]).any (·.id != 2)) with
    | none => options.isEmpty
    | some (parts,report,total) =>
      let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
      valid ids && changes ids == report && bill ids == total &&
        options.all fun other => total ≤ bill other
  adjusted && match shared.repairLimits root allSlots [tinted 2] cap price fixed flexible
      (fun parts => (parts.resolve root.id [0]).any (·.id != 2)) with
  | none => options.isEmpty
  | some (parts,report,total) =>
    let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
    valid ids && changes ids == report && score ids == total &&
      options.all fun other => total ≤ score other

example : (List.range 729).all verifyIncreases = true := by native_decide

end SelectionTest
