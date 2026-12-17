import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Presentation.Selection.Preferences

namespace SelectionQuotasTest
open Gamelib

private abbrev Piece := Visual Nat Unit Bool
private abbrev Rule := VisualRule Nat Nat Unit Bool
private def catalog : List (Asset Nat Piece) :=
  [⟨0,"",⟨0,(),false⟩⟩,⟨1,"",⟨0,(),true⟩⟩,⟨2,"",⟨1,(),true⟩⟩]

private def plan : AssetPlan Nat Nat Piece :=
  .ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun s => [.geometry s] : Nat → List Rule)
    (fun s t => if s == 1 && t == 0 then [.same .color] else [])

private def duplicate := {plan with catalog := catalog ++ [(⟨0,"",⟨1,(),true⟩⟩ : Asset Nat Piece)]}

private def root : Asset Nat Piece := ⟨3,"root",⟨5,(),false⟩⟩
private def reserved := {root with id := 0}
private def shared : AssetPlan Nat Nat Piece := ⟨catalog,fun _ _ => true,fun _ _ _ _ => true⟩

private def allSlots := [0,1,2]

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

end SelectionQuotasTest
