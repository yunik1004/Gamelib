import Gamelib.Verification.Assignment.Optimization
import Gamelib.Verification.Assignment.Impact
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

private def pricePair : Assignment.Objective (Nat × Asset Nat Piece) := .additive (fun b => b.2.id)

private def verifyImpact (mask budget : Nat) (slots : List Nat) : Bool :=
  let requests := (List.range 6).filter mask.testBit
  let costs := fun rs => allSlots.flatMap fun a => allSlots.filterMap fun b =>
    if a+b ≤ budget && (rs : List Nat).all (accepts a b) then some (a+b) else none
  let prices := plain.requestCost req root slots [] [⟨pricePair,budget⟩] pricePair requests
  let reference := Assignment.compareCosts (fun rs =>
    let p := (plain.forRoot root).constrain req rs
    Assignment.minimizeWithin p.compatible (slots.map p.choices) [] [⟨pricePair,budget⟩] pricePair)
    requests
  prices == some reference &&
  match prices with
  | some (.priced initial bs total core) =>
    let idAt := fun s => (bs.find? (·.1 == s)).map (·.2.id) |>.getD 3
    initial == 0 && (costs requests).min? == some total && (costs core).min? == some total &&
      (core.isEmpty == (total == 0)) && bs.map Prod.fst == slots &&
      idAt 0 + idAt 1 == total && requests.all (accepts (idAt 0) (idAt 1)) &&
      core.all fun r => requests.contains r && (costs (core.erase r)).any (· < total)
  | some (.conflict core) =>
    (costs requests).isEmpty && (costs core).isEmpty &&
      core.all fun r => requests.contains r && !(costs (core.erase r)).isEmpty
  | _ => false

example : ((List.range 64).all fun mask => (List.range 5).all fun cap =>
    verifyImpact mask cap [0,1] && verifyImpact mask cap [1,0]) = true := by native_decide

#guard (plain.requestCost req root [0,1] [] [] pricePair [6]).isNone
#guard (plain.requestCost req root [0,0] [] [] pricePair []).isNone
#guard plain.requestCost req root [0,1] [] [] pricePair [] (fun _ => false) matches some .impossible
#guard plain.requestCost req root [0,1] [] [] pricePair [4,4] matches some (.priced 0 _ 2 [4])

private def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
private def pinned := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id) [[1,2],[1,3]]

#guard pinned [] == some (.priced 2 [1,1] 2 [])
#guard pinned [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard pinned [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard pinned [(2,1)] == none

-- A conflict check must stop at the first feasible solution even if the
-- original objective is positive on every assignment in that branch.
#guard Assignment.requestCost (fun _ _ => true) pin [] [] (.ofScore fun xs => xs.count 1)
    (List.replicate 40 [0,1]) [(0,1),(0,0)] == some (.conflict [(0,1),(0,0)])

-- Both pins together force the suffix. Dropping either leaves 2^38 choices
-- with a positive score below the original total.
private def cheaperSuffix (a b : Nat) := !(a == 1 && b == 2 || a == 3 && b == 4)
#guard Assignment.requestCost cheaperSuffix pin [] []
    (.ofScore fun xs => xs.count 1 + xs.count 3)
    ([[0,1],[0,3]] ++ List.replicate 38 [0,2,4]) [(0,1),(1,3)] ==
  some (.priced 0 ([1,3] ++ List.replicate 38 0) 2 [(0,1),(1,3)])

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
  let legal := triples.filter fun ids =>
    ids[2]! > ids[0]! && ids.countP (· != 0) == n &&
      allSlots.all fun s => eligible s ids[s]!
  let chosen := p.assembleWhere root allSlots (meets [quota .path n])
  let pruned := p.assembleCounted root allSlots [tinted n]
  let ids := fun (parts : Assembly Nat Nat Piece) =>
    allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
  let admitted := legal.filter fun row => row[1]! != row[0]!
  let pass := admitted.find? fun row => row[1]! == 1
  let fail := admitted.find? fun row => row[1]! != 1
  let audit := p.auditRule root allSlots [tinted n]
    (fun parts => (parts.resolve root.id [1]).any (·.id == 1))
    (fun parts => (ids parts)[1]! != (ids parts)[0]!)
  chosen.map ids == legal.head? && pruned.map ids == legal.head? &&
    match audit with
    | .infeasible => admitted.isEmpty
    | .always a => pass == some (ids a) && fail.isNone
    | .never b => pass.isNone && fail == some (ids b)
    | .mixed a b => pass == some (ids a) && fail == some (ids b)
    | _ => false

#guard duplicate.auditRule root [0,0] [] (fun _ => true) matches .duplicateIds
#guard shared.auditRule root [0,0] [] (fun _ => true) matches .duplicateSlots
#guard shared.auditRule root [] [] (fun _ => false) matches .never _
#guard shared.auditRule root [] [] (fun _ => true) matches .always _
#guard shared.auditRule root [] [] (fun _ => true) (fun _ => false) matches .infeasible
#guard shared.auditRule reserved [0] [tinted 0] (fun _ => true) matches .infeasible
#guard match shared.auditRule root [0] [] (fun parts =>
    (parts.resolve root.id [0]).any (·.id == 2)) with
  | .mixed pass fail =>
    (pass.resolve root.id [0]).any (·.id == 2) && (fail.resolve root.id [0]).any (·.id == 0)
  | _ => false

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
  let tied := inside.filter fun ids => some (mixed ids) == optimum.map Prod.snd
  let ids := fun bs : List (Nat × Asset Nat Piece) => bs.map fun b => b.2.id
  let classified := match p.classifyMinimum root allSlots
      [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
      (fun parts => (parts.resolve root.id [1]).any (·.id != 2)) with
    | none => false
    | some .impossible => inside.isEmpty
    | some (.unique xs) => tied == [ids xs]
    | some (.multiple xs ys) =>
      tied.head? == some (ids xs) && tied.contains (ids ys) && ids xs != ids ys
  let support := p.optimalIds root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  let expectedSupport := optimum.map fun (_,total) =>
    (total, allSlots.map fun slot =>
      (slot, allSlots.filter fun i => tied.any fun xs => xs[slot]! == i))
  let byId := allSlots.all fun slot =>
    let costs := allSlots.filterMap fun i =>
      let matching := inside.filter fun ids => ids[slot]! == i
      (matching.map mixed).min?.map fun total => (i,total)
    let tied := allSlots.filter fun i =>
      inside.any fun ids => ids[slot]! == i && some (mixed ids) == optimum.map Prod.snd
    let found := p.minimumById root allSlots slot
      [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
      (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
    let assemblies := p.assembliesById root allSlots slot
      [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
      (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
    let first := costs.filterMap fun (i,n) =>
      (inside.find? fun ids => ids[slot]! == i && mixed ids == n).map fun ids => (i,ids,n)
    found == some costs && found.map Assignment.cheapestKeys == some tied &&
      assemblies.map (List.map fun (i,parts,n) => (i,read (parts,n))) == some first
  chosen.map read == expected && actual.map read == target && capped.map read == optimum &&
    classified && support == expectedSupport && byId

#guard (Assignment.minimizeWith (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  (.additive id)).map Prod.snd == some 128

example : ((List.range 512).all fun mask => (List.range 4).all (verifyBalance mask)) = true := by
  native_decide

-- There are two feasible keys but only one reaches the minimum.
private def classify (key : Nat → Nat) (rows : List (List Nat)) :=
  Assignment.classifyMinimumBy (fun _ _ => true) key rows [] [] (.additive (· / 10))

#guard classify id [] == .unique []
#guard classify id [[10],[]] == .impossible
#guard classify id [[20,10,10],[21]] == .unique [10,21]
#guard classify id [[20,10,11],[21]] == .multiple [10,21] [11,21]
#guard classify (· / 10) [[20,10,11],[21]] == .unique [10,21]
#guard classify id [[10,11],[21,22]] == .multiple [10,21] [11,21]
#guard classify id (List.replicate 30 [10,20]) == .unique (List.replicate 30 10)
#guard classify (· / 10) (List.replicate 30 [10,11]) == .unique (List.replicate 30 10)

#guard Assignment.optimalSupport (fun _ _ : Nat => true) id [] [] [] (.ofScore fun _ => 7) ==
  some (7,[])
#guard Assignment.optimalSupport (fun _ _ : Nat => true) id [[]] [] [] (.additive id) == none
#guard Assignment.optimalSupport (fun _ _ : Nat => true) (· % 3)
  [[5,1,2,4],[0,9]] [] [] (.additive fun x => x / 3) == some (0,[[2,1],[0]])
#guard Assignment.optimalSupport (fun _ _ : Nat => true) id
  (List.replicate 40 [2,1,1]) [] [] (.additive id) == some (40,List.replicate 40 [1])

private def prices := shared.minimumById root
private def free : Assignment.Objective (Nat × Asset Nat Piece) := .ofScore fun _ => 0

#guard shared.optimalIds root [1,0] [] [] free
  (fun parts => (parts.resolve root.id [0]).any (·.id == 1)) ==
    some (0,[(1,[0,1,2]),(0,[1])])
#guard shared.optimalIds root [0,0] [] [] free == none
#guard shared.optimalIds root [1] [] [] free (fun _ => false) == none
#guard ({shared with catalog := catalog ++ catalog}).optimalIds root [0] [] [] free == none
#guard (shared.classifyMinimum root [0,0] [] [] free).isNone
#guard (({shared with catalog := catalog ++ catalog}).classifyMinimum root [0] [] [] free).isNone
#guard shared.classifyMinimum root [] [] [] free matches some (.unique [])
#guard shared.classifyMinimum root [0] [] [] free (fun _ => false) matches some .impossible
#guard prices [0,1] 0 [] [] free == some [(0,0),(1,0),(2,0)]
#guard prices [0,1] 2 [] [] free == none
#guard prices [0,0] 0 [] [] free == none
#guard shared.minimumById root [0,1] 0 [] [] free (fun _ => false) == some []
#guard ({shared with catalog := catalog ++ catalog}).minimumById root [0] 0 [] [] free == none

#guard (shared.assembliesById root [0,1] 2 [] [] free).isNone
#guard (shared.assembliesById root [0,0] 0 [] [] free).isNone
#guard (shared.assembliesById root [0,1] 0 [] [] free (fun _ => false)).any List.isEmpty
#guard Assignment.solutionsByKey (fun _ _ => true)
  (fun n : Nat => n % 3) [[5,3,2,1,0,4],[1]] 0 [] [] (.additive id) ==
    [(2,[2,1],3),(0,[0,1],1),(1,[1,1],2)]
#guard Assignment.solutionsByKey (fun _ _ => true)
  (fun n : Nat => n % 2) [[3,1,2,0],[9,7]] 0 [] [] (.ofScore List.length) ==
    [(1,[3,9],2),(0,[2,9],2)]

private def grouped (i : Nat) := Assignment.minimumByKey (fun _ _ => true)
  (fun n : Nat => n % 3) [[5,3,2,1,0,4],[1]] i [] [] (.additive id)
#guard grouped 0 == [(2,3),(0,1),(1,2)]
#guard grouped 2 == []
#guard Assignment.cheapestKeys (grouped 0) == [0]
#guard Assignment.cheapestKeys [(3,4),(2,1),(1,1)] == [2,1]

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

-- Assign each of the eight possible selections a cost from 1 to 3.
-- Compare the first minimum in candidate order, including ties across branches.
private def firstMinimum (code : Nat) : Bool :=
  let choices := [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]]
  let price := fun xs : List Nat => code / 3^(xs.foldl (fun n x => 2*n+x) 0) % 3 + 1
  let objective : Assignment.Objective Nat :=
    ⟨price,fun _ _ => 1,by intros; unfold price; omega⟩
  let expected := do
    let n ← (choices.map price).min?
    let xs ← choices.find? fun xs => price xs == n
    return (xs,n)
  Assignment.minimizeWithin (fun _ _ => true) (List.replicate 3 [0,1]) [] [] objective == expected

example : ((List.range (3^8)).all firstMinimum) = true := by native_decide

-- A rejected low score cannot replace a feasible assignment.
#guard Assignment.minimizeWithin (fun _ _ : Nat => true) [[5,0,3,1],[0,1]] [] []
  (.additive id) (fun xs => xs.sum ≥ 3) == some ([3,0],3)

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

private def countIntervals : List (Interval Nat) :=
  [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨0,2,by decide⟩,
   ⟨1,1,by decide⟩,⟨1,2,by decide⟩,⟨2,2,by decide⟩]

-- Each row ranges over all subsets of three candidates. Compare every
-- verdict with the Cartesian product, ignoring compatibility.
private def certifyCounts : Bool :=
  let masks := List.range 8
  let rows := masks.map fun code => (List.range 3).filter code.testBit
  let rules : List (Assignment.CountRule Nat) :=
    masks.flatMap fun code => countIntervals.map fun i => ⟨code.testBit,i⟩
  rows.all fun a => rows.all fun b =>
    let picks := a.flatMap fun x => b.map fun y => [x,y]
    rules.all fun old => rules.all fun new =>
      new.impliedBy [a,b] [old] ==
        picks.all fun xs => !old.accepts xs || new.accepts xs

example : certifyCounts = true := by native_decide

private def exactlyOne : Assignment.CountRule Nat := ⟨(· == 1),⟨1,1,by decide⟩⟩
#guard exactlyOne.impliedBy [[1],[0]] []
#guard !exactlyOne.impliedBy [[1],[0,1]] []
#guard exactlyOne.impliedBy [[0,1],[0,1]]
  [⟨(· == 1),⟨1,2,by decide⟩⟩,⟨(· != 0),⟨0,1,by decide⟩⟩]
-- One row can lose a hit. Two required nonzero entries still force a one.
#guard (Assignment.CountRule.mk (· == 1) ⟨1,2,by decide⟩).impliedBy [[0,1],[0,2]]
  [⟨(· != 0),⟨2,2,by decide⟩⟩]
private def oneZero : Assignment.CountRule Nat := ⟨(· == 0),⟨1,1,by decide⟩⟩
#guard exactlyOne.impliedBy [[0,1],[0,1]] [oneZero]
#guard !exactlyOne.impliedBy [[0,1],[0,1,2]] [oneZero]
#guard !exactlyOne.impliedBy [[0,1],[0,1]] [⟨(· ≤ 1),⟨2,2,by decide⟩⟩]
-- The second row forces a hit on the new test only.
#guard (Assignment.CountRule.mk (· != 0) ⟨2,2,by decide⟩).impliedBy [[0,1],[2]] [exactlyOne]
#guard !exactlyOne.impliedBy [] []
#guard exactlyOne.impliedBy [[]] []
#guard exactlyOne.impliedBy [[0],[0]] [exactlyOne]
-- Together the premises force the third value, but neither does so alone.
#guard !(Assignment.CountRule.mk (· == 2) ⟨1,1,by decide⟩).impliedBy [[0,1,2]]
  [⟨(· != 0),⟨1,1,by decide⟩⟩,⟨(· != 1),⟨1,1,by decide⟩⟩]

-- The two bits represent the old and new predicates. Each row can
-- contain any subset of the four possible truth pairs.
private def threeRows : Bool :=
  let sets := (List.range 16).map fun code => (List.range 4).filter code.testBit
  let ranges := countIntervals ++ [⟨0,3,by decide⟩,⟨1,3,by decide⟩,
    ⟨2,3,by decide⟩,⟨3,3,by decide⟩]
  sets.all fun a => sets.all fun b => sets.all fun c =>
    let picks := a.flatMap fun x => b.flatMap fun y => c.map fun z => [x,y,z]
    ranges.all fun i =>
      let old : Assignment.CountRule Nat := ⟨fun x => x.testBit 0,i⟩
      let eligible := picks.filter old.accepts
      ranges.all fun j =>
        let new : Assignment.CountRule Nat := ⟨fun x => x.testBit 1,j⟩
        new.impliedBy [a,b,c] [old] == eligible.all new.accepts

example : threeRows = true := by native_decide

end SelectionTest
