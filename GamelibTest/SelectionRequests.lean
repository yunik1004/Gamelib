import Gamelib.Presentation.Selection.Preferences
import Gamelib.Verification.Assignment.Impact

namespace SelectionRequestsTest
open Gamelib

private abbrev Piece := Visual Nat Unit Bool
private abbrev Rule := VisualRule Nat Nat Unit Bool
private def catalog : List (Asset Nat Piece) :=
  [⟨0,"",⟨0,(),false⟩⟩,⟨1,"",⟨0,(),true⟩⟩,⟨2,"",⟨1,(),true⟩⟩]

private def plan : AssetPlan Nat Nat Piece :=
  .ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun s => [.geometry s] : Nat → List Rule)
    (fun s t => if s == 1 && t == 0 then [.same .color] else [])

private def root : Asset Nat Piece := ⟨3,"root",⟨5,(),false⟩⟩

private def allSlots := [0,1,2]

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

end SelectionRequestsTest
