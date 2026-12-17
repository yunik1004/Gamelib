import Gamelib.Presentation.Selection.Budgets

namespace SelectionBudgetsTest
open Gamelib

private abbrev Piece := Visual Nat Unit Bool

private def catalog : List (Asset Nat Piece) :=
  [⟨0,"",⟨0,(),false⟩⟩,⟨1,"",⟨0,(),true⟩⟩,⟨2,"",⟨1,(),true⟩⟩]

private def root : Asset Nat Piece := ⟨3,"root",⟨5,(),false⟩⟩

private def shared : AssetPlan Nat Nat Piece := ⟨catalog,fun _ _ => true,fun _ _ _ _ => true⟩

private def allSlots := [0,1,2]

private def tinted (n : Nat) : Assignment.CountRule (Nat × Asset Nat Piece) :=
  ⟨fun b => b.2.content.color,⟨n,n,Nat.le_refl n⟩⟩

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

end SelectionBudgetsTest
