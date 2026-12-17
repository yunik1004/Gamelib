import Gamelib.Presentation.Hierarchy.Repair

namespace HierarchyRepairTest
open Gamelib

private def catalog : List (Asset Nat Bool) :=
  [⟨0,"frame",false⟩,⟨1,"shade",false⟩,⟨2,"shade",true⟩]

-- Both hands reuse the frame. Their shades must differ.
private def plan : AssetPlan Nat (List Nat) Bool where
  catalog := catalog
  eligible path a := if path.length < 2 then a.id == 0 else a.id != 0
  relates p q a b := p != [0,2] || q != [1,2] || a.content != b.content

private def paths := [[1,2],[0],[1],[],[0,2]]

private def instanceAt (path : List Nat) (a : Asset Nat Bool)
    (links : List (Mount Nat (List Nat)) := []) : Part (List Nat) Nat (Asset Nat Bool) :=
  ⟨⟨path,"",a⟩,links⟩

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def dark : Asset Nat Bool := ⟨1,"shade",false⟩
private def light : Asset Nat Bool := ⟨2,"shade",true⟩
private def imported (left right : Asset Nat Bool) : AssetPlan.Hierarchy Nat Nat Bool :=
  [instanceAt [] frame [⟨0,[0]⟩,⟨1,[1]⟩],
   instanceAt [0] frame [⟨2,[0,2]⟩],instanceAt [1] frame [⟨2,[1,2]⟩],
   instanceAt [0,2] left,instanceAt [1,2] right]

private def expensive (p : List Nat) := if p == [1,2] then 8 else 2

private abbrev Binding := List Nat × Asset Nat Bool
private def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (· + 1)

private def single := [[],[0],[0,2]]
private def otherSide := [[],[1],[1,2]]
private def oneLight : Assignment.CountRule Binding :=
  ⟨fun b => b.2.content,⟨1,1,Nat.le_refl _⟩⟩

private def sourceRule (id : Nat) (asset : Asset Nat Bool) := asset.id == id
private def frames : MountGroup (List Nat) Nat Nat where
  quota := {
    paths := [⟨[],[0]⟩,⟨[],[1]⟩,⟨[],[0]⟩]
    rules := [0]
    count := ⟨1,1,by decide⟩
    unit := .asset }
  each := [⟨[2],[2],some []⟩]

private def bright := AssetPlan.Hierarchy.acceptsGroups sourceRule [frames]
private def flexible := {plan with relates := fun _ _ _ _ => true}

private def aliases (unit : MountUnit) (n : Nat) : MountGroup (List Nat) Nat Nat where
  quota := {
    paths := [⟨[],[0,2]⟩,⟨[0],[2]⟩,⟨[0],[2]⟩,⟨[],[9]⟩]
    rules := [2]
    unit := unit
    count := ⟨n,n,Nat.le_refl n⟩ }
  each := []

private def requests : Nat → AssetPlan.TreeRules Nat Nat Bool Nat
  | 0 => {groups := [aliases .asset 1]}
  | 1 => {counts := [⟨fun b => b.2.id == 1,⟨1,2,by decide⟩⟩]}
  | 2 => {limits := [⟨memory,4⟩]}
  | 3 => {groups := [frames], limits := [⟨memory,6⟩]}
  | 4 => {counts := [oneLight]}
  | _ => {}

-- Every pair is feasible. The three requests force a mixed pair over budget.
#guard match flexible.diagnoseTree sourceRule paths requests [5,0,1,0,2] with
  | .conflict core => core == [1,0,2]
  | _ => false
#guard match flexible.diagnoseTree sourceRule paths requests [3,2] with
  | .built parts => bright parts && (flexible.auditTree paths parts).isEmpty
  | _ => false
#guard match flexible.diagnoseTree sourceRule paths requests [0] (fun _ => false) with
  | .impossible => true
  | _ => false
#guard match {plan with catalog := []}.diagnoseTree sourceRule paths requests [3] with
  | .impossible => true
  | _ => false
#guard match {plan with catalog := catalog ++ catalog}.diagnoseTree sourceRule paths requests [] with
  | .duplicateIds => true
  | _ => false
#guard match plan.diagnoseTree sourceRule [[],[]] requests [] with
  | .duplicatePaths => true
  | _ => false
#guard match plan.diagnoseTree sourceRule [[],[0,2]] requests [] with
  | .missingPath p => p == [0]
  | _ => false

private def permits (ls : List Nat) (left right : Bool) :=
  ls.all fun l => match l with
    | 0 => left
    | 1 => !left || !right
    | 2 => left == right
    | 3 => left && right
    | 4 => left != right
    | _ => true

private def possiblePair (ls : List Nat) :=
  [false,true].any fun l => [false,true].any (permits ls l)

private def checkDiagnosis (ls : List Nat) :=
  match flexible.diagnoseTree sourceRule paths requests ls with
  | .built parts =>
    match parts.source [0,2], parts.source [1,2] with
    | some l, some r => permits ls l.content r.content && (flexible.auditTree paths parts).isEmpty
    | _, _ => false
  | .conflict core => !possiblePair ls && !possiblePair core && core.isSublist ls &&
      core.all fun l => possiblePair (core.erase l)
  | _ => false

example : ((List.range 32).all fun mask =>
    let ls := (List.range 5).filter (mask.testBit ·)
    checkDiagnosis ls && checkDiagnosis ls.reverse) = true := by native_decide

private def weight (l : Nat) := if l == 0 then 5 else 1

#guard (flexible.repairTree sourceRule paths requests weight [2] [0,1]).any
  fun (parts,unmet,total) => bright parts && unmet == [1] && total == 1
#guard (flexible.repairTree sourceRule paths requests weight [2] [0,1,1]).any
  fun (parts,unmet,total) => bright parts && unmet == [1,1] && total == 2
#guard (flexible.repairTree sourceRule paths requests weight [2] [0,1] (fun p => !bright p)).any
  fun (parts,unmet,total) => !bright parts && unmet == [0] && total == 5
#guard (flexible.repairTree sourceRule paths requests (fun _ => 0) [0,2] [1]).any
  fun (_,unmet,total) => unmet == [1] && total == 0
#guard (flexible.repairTree sourceRule paths requests weight [0,1,2] []).isNone
#guard (flexible.repairTree sourceRule [[],[0,2]] requests weight [] []).isNone
#guard (flexible.repairTree sourceRule [[],[]] requests weight [] []).isNone
#guard ({flexible with catalog := catalog ++ catalog}.repairTree sourceRule paths requests
  weight [] []).isNone
#guard (flexible.repairTree sourceRule paths requests weight [] [] (fun _ => false)).isNone
#guard (flexible.repairTree sourceRule paths requests weight [] []).any
  fun (parts,unmet,total) => parts.bindings.map Prod.fst == paths && unmet.isEmpty && total == 0

private def checkRepair (cost : Nat → Nat) (code : Nat) :=
  let labels := List.range 5
  let required := labels.filter fun i => code / 3^i % 3 == 1
  let prefs := labels.filter fun i => code / 3^i % 3 == 2
  let missed := fun a b => prefs.filter fun i => !permits [i] a b
  match flexible.repairTree sourceRule paths requests cost required prefs with
  | none => !possiblePair required
  | some (parts,unmet,total) =>
    match parts.source [0,2], parts.source [1,2] with
    | some l, some r =>
      (flexible.auditTree paths parts).isEmpty && permits required l.content r.content &&
      unmet == missed l.content r.content && total == (unmet.map cost).sum &&
      unmet == AssetPlan.TreeRules.missed sourceRule requests prefs parts &&
      (AssetPlan.TreeRules.missed sourceRule requests required parts).isEmpty &&
      [false,true].all fun a => [false,true].all fun b =>
        !permits required a b || total ≤ ((missed a b).map cost).sum
    | _, _ => false

example : ((List.range 243).all fun code =>
    checkRepair weight code && checkRepair id code &&
    checkRepair (fun _ => 1) code) = true := by native_decide

-- Equal penalties can correspond to different missed labels.
#guard (flexible.repairRebuild sourceRule [paths] requests (fun _ => 1) [2] [0,1]
  (imported dark dark) expensive expensive).any fun (r,missed,penalty) =>
    missed == [0] && penalty == 1 && r.changed.isEmpty && r.total == 0
#guard (flexible.repairRebuild sourceRule [paths] requests weight [2] [0,1]
  (imported dark dark) expensive expensive).any fun (r,missed,penalty) =>
    missed == [1] && penalty == 1 && r.changed == [[1,2],[0,2]] && r.total == 10
#guard (flexible.repairRebuild sourceRule [single,paths] requests weight [] [3]
  (imported light dark) expensive (fun _ => 1)).any fun (r,missed,penalty) =>
    r.paths == single && missed.isEmpty && penalty == 0 && r.total == 2 &&
    r.changed.isEmpty && r.removed == [[1],[1,2]]
#guard (flexible.repairRebuild sourceRule [single,paths] requests weight [] [3]
  (imported light dark) expensive expensive).any fun (r,_,_) =>
    r.paths == paths && r.removed.isEmpty && r.total == 8 && r.changed == [[1,2]]
#guard (flexible.repairRebuild sourceRule [paths] requests weight [] []
  [instanceAt [] frame [⟨0,[0]⟩]] expensive expensive).isNone
#guard (flexible.repairLayouts sourceRule [] requests weight [] [] memory).isNone
#guard (flexible.repairLayouts sourceRule [paths,single] requests weight [] [] memory
  (fun _ => false)).isNone
#guard (flexible.repairLayouts sourceRule [[[],[1,2]],otherSide,single] requests weight [] []
  memory).any fun r => r.paths == otherSide && r.score == 3 && r.penalty == 0
#guard (flexible.repairLayouts sourceRule [otherSide,single] requests weight [0] [] memory).any
  fun r => r.paths == single && r.score == 4

private def checkRebuild (code : Nat) (left right : Bool) :=
  let labels := List.range 5
  let required := labels.filter fun i => code / 3^i % 3 == 1
  let prefs := labels.filter fun i => code / 3^i % 3 == 2
  let missed := fun a b => prefs.filter fun i => !permits [i] a b
  let edits := fun a b => (if left == a then 0 else 2) + (if right == b then 0 else 8)
  let old := imported (if left then light else dark) (if right then light else dark)
  match flexible.repairRebuild sourceRule [paths] requests weight required prefs old
      expensive expensive with
  | none => !possiblePair required
  | some (r,unmet,total) =>
    match r.parts.source [0,2], r.parts.source [1,2] with
    | some l, some h =>
      permits required l.content h.content && unmet == missed l.content h.content &&
      total == (unmet.map weight).sum && r.total == edits l.content h.content &&
      [false,true].all fun a => [false,true].all fun b =>
        let price := ((missed a b).map weight).sum
        !permits required a b || total < price || (total == price && r.total ≤ edits a b)
    | _, _ => false

example : ((List.range 243).all fun code =>
    [false,true].all fun l => [false,true].all (checkRebuild code l)) = true := by native_decide

end HierarchyRepairTest
