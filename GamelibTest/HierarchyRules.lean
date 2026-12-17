import Gamelib.Presentation.Hierarchy.Diagnosis.Audit

namespace HierarchyRulesTest
open Gamelib

private def catalog : List (Asset Nat Bool) :=
  [⟨0,"frame",false⟩,⟨1,"shade",false⟩,⟨2,"shade",true⟩]

-- Both hands reuse the frame. Their shades must differ.
private def plan : AssetPlan Nat (List Nat) Bool where
  catalog := catalog
  eligible path a := if path.length < 2 then a.id == 0 else a.id != 0
  relates p q a b := p != [0,2] || q != [1,2] || a.content != b.content

private def paths := [[1,2],[0],[1],[],[0,2]]
private abbrev Binding := List Nat × Asset Nat Bool
private def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (· + 1)

private def single := [[],[0],[0,2]]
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

private def permits (ls : List Nat) (left right : Bool) :=
  ls.all fun l => match l with
    | 0 => left
    | 1 => !left || !right
    | 2 => left == right
    | 3 => left && right
    | 4 => left != right
    | _ => true

#guard (flexible.findTree? sourceRule requests [] []).isNone
#guard (flexible.findTree? sourceRule requests [] [[[0]], [[],[]]]).isNone
#guard (flexible.findTree? sourceRule requests [] [[[0]],single,paths]).map (·.paths) == some single
#guard (flexible.findTree? sourceRule requests [] [paths,single]).map (·.paths) == some paths
#guard (flexible.findTree? sourceRule requests [] [single,paths]
  (fun h => (h.source [1,2]).isSome)).map (·.paths) == some paths
#guard (flexible.findTree? sourceRule requests [0,1,2] [paths]).isNone
#guard ({plan with catalog := catalog ++ catalog}.findTree? sourceRule requests [] [paths]).isNone
#guard (flexible.findTree? sourceRule requests [0,2] [paths]).any fun x =>
  AssetPlan.TreeRules.missed sourceRule requests [1,0,4,1,2] x.parts == [1,4,1]

private def treeVerdict (layouts : List (List (List Nat))) :=
  flexible.auditTreeRule sourceRule requests [] layouts
    (fun h => (h.source [1,2]).isSome)

#guard treeVerdict [] matches .infeasible
#guard treeVerdict [paths] matches .always _
#guard treeVerdict [single] matches .never _
#guard match treeVerdict [single,paths] with
  | .mixed pass fail => pass.paths == paths && fail.paths == single
  | _ => false
#guard match treeVerdict [paths,single,[[0]],[[],[]]] with
  | .invalidLayout ps => ps == [[0]]
  | _ => false
#guard treeVerdict [[[],[]]] matches .invalidLayout _
#guard treeVerdict [[[],[1,2]]] matches .invalidLayout _
#guard {plan with catalog := catalog ++ catalog}.auditTreeRule sourceRule requests [] [[]] bright
  matches .duplicateIds

private def pairIndex (left right : Bool) : Nat :=
  (if left then 2 else 0) + (if right then 1 else 0)

private def checkTreeAudit (labels : List Nat) (mask : Nat) (reverse : Bool) :=
  let ps := if reverse then paths.reverse else paths
  let admitted := fun l r => permits labels l r && (l || !r)
  let expected := fun b => [false,true].any fun l => [false,true].any fun r =>
    admitted l r && mask.testBit (pairIndex l r) == b
  let inspect := fun (h : AssetPlan.Hierarchy Nat Nat Bool) (f : Bool → Bool → Bool) =>
    match h.source [0,2], h.source [1,2] with
    | some l, some r => f l.content r.content
    | _, _ => false
  let rule := fun h => inspect h fun l r => mask.testBit (pairIndex l r)
  let valid := fun (x : AssetPlan.TreeExample Nat Nat Bool) verdict =>
    x.paths == ps && (flexible.auditTree ps x.parts).isEmpty &&
    inspect x.parts admitted && rule x.parts == verdict
  match flexible.auditTreeRule sourceRule requests labels [ps] rule
      (fun h => inspect h fun l r => l || !r) with
  | .always pass => valid pass true && !expected false
  | .never fail => valid fail false && !expected true
  | .mixed pass fail => valid pass true && valid fail false
  | .infeasible => !expected true && !expected false
  | _ => false

example : ((List.range 32).all fun code =>
    let labels := (List.range 5).filter code.testBit
    (List.range 16).all fun mask => [false,true].all (checkTreeAudit labels mask)) = true := by
  native_decide

-- Enumerate all four shade pairs independently of the assembly solver.
private def checkExplanation (labels : List Nat) (mask : Nat) :=
  let seen := fun ls v => [false,true].any fun l => [false,true].any fun r =>
    permits ls l r && mask.testBit (pairIndex l r) == v
  let rule := fun (p : AssetPlan.Hierarchy Nat Nat Bool) =>
    match p.source [0,2], p.source [1,2] with
    | some l, some r => mask.testBit (pairIndex l.content r.content)
    | _, _ => false
  match flexible.explainTreeRule sourceRule requests labels [paths] rule with
  | none => seen labels true == seen labels false
  | some (v,core) =>
    core.isSublist labels && seen labels v && !seen core (!v) &&
      core.all fun l => seen (core.erase l) (!v)

example : ((List.range 32).all fun code =>
    let labels := (List.range 5).filter code.testBit
    (List.range 16).all fun mask =>
      checkExplanation labels mask && checkExplanation labels.reverse mask) = true := by
  native_decide

private def leftBright (p : AssetPlan.Hierarchy Nat Nat Bool) :=
  (p.source [0,2]).any (·.content)

#guard flexible.explainTreeRule sourceRule requests [0,0,5] [paths] leftBright == some (true,[0])
#guard flexible.explainTreeRule sourceRule requests [0] [paths] (fun p => !leftBright p) ==
  some (false,[0])
#guard flexible.explainTreeRule sourceRule requests [] [paths] leftBright leftBright ==
  some (true,[])
#guard flexible.explainTreeRule sourceRule requests [] [paths] bright (fun _ => false) == none
#guard flexible.explainTreeRule sourceRule requests [0] [paths,[[0]]] leftBright == none
#guard flexible.explainTreeRule sourceRule requests [] [single,paths] (fun p =>
  (p.source [1,2]).isSome) == none
#guard {plan with catalog := catalog ++ catalog}.explainTreeRule sourceRule requests [] [paths]
  (fun _ => true) == none

private def cheapest (price : Nat → Nat) :=
  flexible.minimumTreeExplanation sourceRule requests [3,0,2] [paths] bright price

#guard cheapest (fun _ => 0) == some (true,[3])
#guard cheapest (fun i => if i == 3 then 4 else 1) == some (true,[0,2])
#guard cheapest (fun i => if i == 3 then 2 else 1) == some (true,[3])
#guard flexible.minimumTreeExplanation sourceRule requests [0,3] [paths] leftBright ==
  some (true,[3])
#guard flexible.minimumTreeExplanation sourceRule requests [0,3] [paths] leftBright
  (fun _ => 0) leftBright == some (true,[])
#guard flexible.minimumTreeExplanation sourceRule requests [0,0,5] [paths]
  (fun h => !leftBright h) == some (false,[0])
#guard flexible.minimumTreeExplanation sourceRule requests [0] [paths,[[0]]] leftBright == none
#guard flexible.minimumTreeExplanation sourceRule requests [0] [paths] leftBright
  (fun _ => 0) (fun _ => false) == none

-- Compare with every subset of the supplied labels, including zero-price labels.
private def checkMinimum (labels : List Nat) (mask : Nat) (price : Nat → Nat) :=
  let seen := fun ls v => [false,true].any fun l => [false,true].any fun r =>
    permits ls l r && mask.testBit (pairIndex l r) == v
  let rule := fun (p : AssetPlan.Hierarchy Nat Nat Bool) =>
    match p.source [0,2], p.source [1,2] with
    | some l, some r => mask.testBit (pairIndex l.content r.content)
    | _, _ => false
  match flexible.minimumTreeExplanation sourceRule requests labels [paths] rule price with
  | none => seen labels true == seen labels false
  | some (v,core) =>
    let score := (core.map price).sum
    core.isSublist labels && seen labels v && !seen core (!v) &&
      (List.range 32).all fun code =>
        let xs := labels.filter code.testBit
        let other := (xs.map price).sum
        seen xs (!v) || score < other || (score == other && core.length ≤ xs.length)

example : ((List.range 32).all fun code =>
    let labels := (List.range 5).filter code.testBit
    (List.range 16).all fun mask =>
      checkMinimum labels mask (fun _ => 0) &&
      checkMinimum labels.reverse mask (fun i => if i == 3 then 5 else i%2)) = true := by
  native_decide

private def rightBright (p : AssetPlan.Hierarchy Nat Nat Bool) :=
  (p.source [1,2]).any (·.content)

#guard flexible.enforceTreeRule sourceRule requests [0] [2,3] [paths] leftBright == some []
#guard flexible.enforceTreeRule sourceRule requests [0] [1,3] [paths] bright == some [3]
#guard flexible.enforceTreeRule sourceRule requests [0] [1,3] [paths] bright
  (keep := [fun p => !rightBright p]) == none
#guard flexible.enforceTreeRule sourceRule requests [0] [1,3] [paths] leftBright
  (keep := [rightBright,fun p => !rightBright p]) == some []
#guard flexible.enforceTreeRule sourceRule requests [] [3] [paths] leftBright
  (accept := fun _ => false) == none
#guard flexible.enforceTreeRule sourceRule requests [1,3] [] [paths] (fun _ => true) == none
#guard flexible.enforceTreeRule sourceRule requests [] [0,3] [paths,[[0]]] leftBright == none
#guard flexible.enforceTreeRule sourceRule requests [] [0] [] leftBright == none

-- Label 5 adds no constraint. The rule already holds without any labels.
#guard let labels := List.replicate 100000 5
  flexible.enforceTreeRule sourceRule requests [] labels [[[]]] (fun _ => true) id == some [] &&
    flexible.minimumTreeExplanation sourceRule requests labels [[[]]] (fun _ => true) id ==
      some (true, [])

-- Check every candidate subset against the four possible shade pairs.
private def checkEnforcement (required : List Nat) (mask protect : Nat) (price : Nat → Nat) :=
  let candidates := List.range 5
  let pairs := [false,true].flatMap fun l => [false,true].map fun r => (l,r)
  let allowed := fun l r => mask.testBit (pairIndex l r)
  let works := fun ls =>
    let live := pairs.filter fun (l,r) => permits (required ++ ls) l r
    !live.isEmpty && live.all (fun (l,r) => allowed l r) &&
      (!protect.testBit 0 || live.any Prod.fst) && (!protect.testBit 1 || live.any Prod.snd)
  let target := fun p => allowed (leftBright p) (rightBright p)
  let keep := (if protect.testBit 0 then [leftBright] else []) ++
    (if protect.testBit 1 then [rightBright] else [])
  let choices := (List.range 32).map fun code => candidates.filter code.testBit
  match flexible.enforceTreeRule sourceRule requests required candidates [paths] target price
      (keep := keep) with
  | none => !choices.any works
  | some ls =>
    let total := (ls.map price).sum
    ls.isSublist candidates && works ls && choices.all fun ys =>
      let other := (ys.map price).sum
      !works ys || total < other || (total == other && ls.length ≤ ys.length)

example : ([[],[0],[1],[4]].all fun required =>
    (List.range 16).all fun mask => (List.range 4).all fun protect =>
      checkEnforcement required mask protect (fun _ => 0) &&
      checkEnforcement required mask protect (fun i => if i == 3 then 5 else i%2)) = true := by
  native_decide

private def protectShade (k : Nat) (h : AssetPlan.Hierarchy Nat Nat Bool) :=
  match k with
  | 0 => !leftBright h
  | 1 => leftBright h && rightBright h
  | _ => true

private def lit (h : AssetPlan.Hierarchy Nat Nat Bool) := leftBright h || rightBright h

#guard match flexible.diagnoseEnforcement sourceRule requests [] [0,4] [paths] lit
    protectShade [2,1,0,2] with
  | .conflict core => core == [1,0]
  | _ => false
#guard flexible.diagnoseEnforcement sourceRule requests [1,3] [] [paths] lit protectShade []
  matches .infeasible
#guard flexible.diagnoseEnforcement sourceRule requests [] [] [paths] lit protectShade []
  (accept := fun _ => false) matches .infeasible
#guard flexible.diagnoseEnforcement sourceRule requests [] [0] [paths,[[0]]] lit protectShade []
  matches .invalidLayout _
#guard {plan with catalog := catalog ++ catalog}.diagnoseEnforcement sourceRule requests []
  [0] [[[0]]] lit protectShade [] matches .duplicateIds

-- The two candidate restrictions allow different subsets of the four shade pairs.
private def compareEnforcementDiagnosis (mask : Nat) (ks : List Nat) :=
  let pairs := [false,true].flatMap fun l => [false,true].map fun r => (l,r)
  let passes := fun (l,r) => mask.testBit (pairIndex l r)
  let keep := fun (k : Nat) (l,r) => if k == 0 then !l else if k == 1 then l && r else true
  let works := fun (ps : List Nat) ls =>
    let live := pairs.filter fun (l,r) => permits ls l r
    !live.isEmpty && live.all passes && ps.all fun k => live.any (keep k)
  let options := [[],[0],[4],[0,4]]
  let feasible := fun ps => options.any (works ps)
  let target := fun h => passes (leftBright h,rightBright h)
  match flexible.diagnoseEnforcement sourceRule requests [] [0,4] [paths] target protectShade ks with
  | .noPassing x => !pairs.any passes && !target x.parts
  | .insufficient x => target x.parts && !feasible []
  | .enforced ls => options.contains ls && works ks ls &&
      options.all fun other => !works ks other || ls.length ≤ other.length
  | .conflict core => !core.isEmpty && core.isSublist ks && !feasible core &&
      core.all fun k => feasible (core.erase k)
  | _ => false

example : ((List.range 16).all fun mask =>
    (List.range 8).all fun code =>
      let ks := (List.range 3).filter code.testBit
      compareEnforcementDiagnosis mask ks && compareEnforcementDiagnosis mask ks.reverse) = true := by
  native_decide

end HierarchyRulesTest
