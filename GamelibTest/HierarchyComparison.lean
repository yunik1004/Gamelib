import Gamelib.Presentation.Hierarchy.Diagnosis.Comparison

namespace HierarchyComparisonTest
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

private def pairIndex (left right : Bool) : Nat :=
  (if left then 2 else 0) + (if right then 1 else 0)

private def leftBright (p : AssetPlan.Hierarchy Nat Nat Bool) :=
  (p.source [0,2]).any (·.content)

private def rightBright (p : AssetPlan.Hierarchy Nat Nat Bool) :=
  (p.source [1,2]).any (·.content)

private def protectShade (k : Nat) (h : AssetPlan.Hierarchy Nat Nat Bool) :=
  match k with
  | 0 => !leftBright h
  | 1 => leftBright h && rightBright h
  | _ => true

-- Each case names one of the four possible pairs. The repeated case checks
-- that a preview stays in place even when a different case has no witness.
private def previewPairs (labels : List Nat) (mask : Nat) :=
  let index := fun h => pairIndex (leftBright h) (rightBright h)
  let keys := [2,0,3,2,1]
  let pairs := [false,true].flatMap fun l => [false,true].map fun r => (l,r)
  let live := pairs.filter fun (l,r) => permits labels l r && mask.testBit (pairIndex l r)
  let preview := fun layouts => flexible.treeCaseExamples sourceRule requests labels layouts
    (fun k h => k == index h) keys (fun h => mask.testBit (index h))
  [paths,paths.reverse].all fun first =>
    (preview [first,paths]).any fun rows =>
      rows.map Prod.fst == keys && rows.all fun (k,x) =>
        let expected := live.any fun (l,r) => pairIndex l r == k
        match x with
        | none => !expected
        | some y => expected && y.paths == first && index y.parts == k

example : ((List.range 32).all fun code =>
    (List.range 16).all (previewPairs ((List.range 5).filter code.testBit))) = true := by
  native_decide

#guard (flexible.treeCaseExamples sourceRule requests [] [paths,[[0]]] protectShade []).isNone
#guard ({plan with catalog := catalog ++ catalog}.treeCaseExamples sourceRule requests []
  [paths] protectShade [1]).isNone
#guard flexible.treeCaseExamples sourceRule requests [] [] protectShade [] matches some []
#guard flexible.treeCaseExamples sourceRule requests [] [] protectShade [1] matches some [(1,none)]
#guard (flexible.treeCaseExamples sourceRule requests [] [[[]],paths] protectShade [1]).any
  fun rows => rows.any fun (_,x) => x.any fun y => y.paths == paths

-- Check both differences against the complete set of shade pairs, including
-- changes hidden by the admission predicate and equivalent infeasible rules.
private def compareRules (old new : List Nat) (mask : Nat) :=
  let pairs := [false,true].flatMap fun l => [false,true].map fun r => (l,r)
  let admitted := fun l r => mask.testBit (pairIndex l r)
  let check := fun (xs ys : List Nat)
      (result : Option (AssetPlan.TreeExample Nat Nat Bool × List Nat)) =>
    let differs := fun l r => admitted l r && permits xs l r && !permits ys l r
    match result with
    | none => !pairs.any fun (l,r) => differs l r
    | some (x,failed) =>
      let l := leftBright x.parts
      let r := rightBright x.parts
      x.paths == paths && differs l r && failed == ys.filter (fun k => !permits [k] l r)
  (flexible.compareTreeRules sourceRule requests old new [paths]
    (fun h => admitted (leftBright h) (rightBright h))).any fun change =>
      check old new change.lost && check new old change.gained

example : ((List.range 32).all fun a => (List.range 32).all fun b =>
    let old := (List.range 5).filter a.testBit
    let new := (List.range 5).filter b.testBit
    compareRules old new 15 && compareRules old.reverse new.reverse 6) = true := by
  native_decide

#guard compareRules [3] [4,1,4,1] 15
#guard compareRules [0,1] [1,0,1] 15
#guard compareRules [0] [3] 0
#guard (flexible.compareTreeRules sourceRule requests [] [] [paths,[[0]]]).isNone
#guard ({plan with catalog := catalog ++ catalog}.compareTreeRules sourceRule requests []
  [1] [paths]).isNone
#guard (flexible.compareTreeRules sourceRule requests [0] [3] []).any fun change =>
  change.lost.isNone && change.gained.isNone
#guard (flexible.compareTreeRules sourceRule requests [] [2] [[[]],paths]).any fun change =>
  change.gained.isNone && change.lost.any fun (x,failed) => x.paths == paths && failed == [2]

-- The two predicates agree on the catalog. Enumerating every assignment
-- would visit more than 600 million assemblies in each direction.
private def wide : AssetPlan Nat (List Nat) Bool where
  catalog := [⟨1,"bright",true⟩,⟨2,"dark",false⟩]
  eligible _ _ := true

private def halfBright (byId : Bool) : AssetPlan.TreeRules Nat Nat Bool Unit :=
  { counts := [⟨fun b => if byId then b.2.id == 1 else b.2.content,⟨16,16,by decide⟩⟩] }

#guard (wide.compareTreeRules (fun _ _ => true) halfBright [true] [false]
  [[] :: (List.range 31).map (fun i => [i])]).any fun c => c.lost.isNone && c.gained.isNone

private def halfEach (shade : Bool) : AssetPlan.TreeRules Nat Nat Bool Unit :=
  { counts := [⟨fun b => b.2.content == shade,⟨16,16,by decide⟩⟩] }

#guard (wide.compareTreeRules (fun _ _ => true) halfEach [true] [false]
  [[] :: (List.range 31).map (fun i => [i])]).any fun c => c.lost.isNone && c.gained.isNone

-- An extra bright option breaks the implication in just one layout.
private def extra := { wide with
  catalog := wide.catalog ++ [(⟨3,"alternate",true⟩ : Asset Nat Bool)]
  eligible := fun p a => a.id != 3 || p == [30] }

private def anyBright (byId : Bool) : AssetPlan.TreeRules Nat Nat Bool Unit :=
  { counts := [⟨fun b => if byId then b.2.id == 1 else b.2.content,⟨1,2,by decide⟩⟩] }

#guard (extra.compareTreeRules (fun _ _ => true) anyBright [true] [false]
  [[[],[0]],[[],[30]]]).any fun c => c.lost.isNone && c.gained.any fun row =>
    row.1.paths == [[],[30]] && row.2 == [true] &&
      (row.1.parts.source [30]).map Asset.id == some 3

end HierarchyComparisonTest
