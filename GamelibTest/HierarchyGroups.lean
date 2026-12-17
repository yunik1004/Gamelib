import Gamelib.Presentation.Hierarchy.Groups
import Gamelib.Presentation.Hierarchy.Rebuild

namespace HierarchyGroupsTest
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

#guard bright (imported light light)
#guard (imported dark light).auditSourceGroups sourceRule [frames] ==
  [.detail 0 ⟨[],[0]⟩ [0] [2] (.rejected [0,2] 2)]
#guard (imported light light).auditSourceGroups sourceRule
    [{frames with quota := {frames.quota with unit := .path}}] ==
  [.count 0 2 [(⟨[],[0]⟩,[0]),(⟨[],[1]⟩,[1])]]
#guard (imported light light).auditSourceGroups sourceRule
    [{frames with quota := {frames.quota with paths := [⟨[0],[]⟩,⟨[1],[]⟩]}}] == []
#guard (imported light light ++ [instanceAt [0] frame]).auditSourceGroups sourceRule [frames] ==
  [.invalid (.duplicate [0])]
#guard (plan.minimizeTree paths memory (accept := bright)).isNone
#guard (flexible.minimizeTree paths memory (accept := bright)).any fun (parts,total) =>
  total == 4 && bright parts && (parts.source [0,2]).map Asset.id == some 2 &&
  (parts.source [1,2]).map Asset.id == some 2
#guard (flexible.minimizeTree paths memory [] [⟨memory,3⟩] bright).isNone
#guard (plan.minimizeTrees [paths,single] memory (accept := bright)).any fun (ps,parts,total) =>
  ps == single && bright parts && total == 4
#guard (flexible.rebuildWithin (imported dark light) (fun _ => 1) paths (accept := bright)).any
  fun (parts,changed,total) => bright parts && changed == [[0,2]] && total == 1

private def screened := flexible.screenGroups sourceRule [frames]
#guard !screened.relates [0] [0,2] frame dark
#guard screened.relates [0] [0,2] frame light
#guard screened.relates [0] [1,2] frame dark
#guard screened.relates [0,2] [0] dark frame
#guard !(flexible.screenGroups sourceRule
  [{frames with each := [⟨[],[1],none⟩]}]).eligible [0] frame

#guard (flexible.minimizeGroupedTree sourceRule [frames] paths memory).map Prod.snd == some 4
#guard (flexible.minimizeGroupedTree sourceRule [frames] paths memory [oneLight]).isNone
#guard (flexible.minimizeGroupedTree sourceRule [frames] paths memory [] [⟨memory,3⟩]).isNone
#guard (flexible.minimizeGroupedTree sourceRule [frames] paths memory
  (accept := fun _ => false)).isNone
#guard (flexible.minimizeGroupedTree sourceRule
  [{frames with each := [⟨[],[0],some []⟩]}] single memory).isNone

#guard AssetPlan.Hierarchy.fitsMount paths [0] (some [2])
#guard !AssetPlan.Hierarchy.fitsMount paths [0] (some [])
#guard !AssetPlan.Hierarchy.fitsMount paths [0,3] none
#guard AssetPlan.Hierarchy.fitsMount paths [0,2] (some [])
#guard !(flexible.screenLayout sourceRule [frames] [[],[0]]).eligible [0] frame
#guard (flexible.screenLayout sourceRule [frames] single).eligible [0] frame

-- The right mount lacks a shade slot. Only the left mount can use the frame.
private def alternate := {flexible with
  eligible := fun p a => flexible.eligible p a || (p == [1] && a.id == 1)}
private def uneven := [[1],[0],[],[0,2]]
#guard !(alternate.screenLayout sourceRule [frames] uneven).eligible [1] frame
#guard (alternate.screenLayout sourceRule [frames] uneven).eligible [1] dark
#guard (alternate.minimizeGroupedTree sourceRule [frames] uneven memory).any fun (parts,total) =>
  total == 6 && parts.source [1] == some dark && parts.source [0,2] == some light

private def compareGroups (p : AssetPlan Nat (List Nat) Bool) (ps : List (List Nat))
    (g : MountGroup (List Nat) Nat Nat) :=
  let check := AssetPlan.Hierarchy.acceptsGroups sourceRule [g]
  (p.minimizeGroupedTree sourceRule [g] ps memory).map Prod.snd ==
    (p.minimizeTree ps memory (accept := check)).map Prod.snd

example : ([plan,flexible,alternate].all fun p =>
    [paths,paths.reverse,single,otherSide,uneven,[[0],[]],[[]],[[],[]]].all fun ps =>
    [frames.quota.paths,[⟨[0],[]⟩,⟨[1],[]⟩]].all fun anchors =>
    [MountUnit.asset,.path].all fun unit =>
    [[],[2]].all fun suffix =>
    [none,some [],some [2]].all fun slots =>
    [0,1,2].all fun id =>
      compareGroups p ps {
        quota := {frames.quota with paths := anchors, unit := unit}
        each := [⟨suffix,[id],slots⟩] }) = true := by native_decide

private def aliases (unit : MountUnit) (n : Nat) : MountGroup (List Nat) Nat Nat where
  quota := {
    paths := [⟨[],[0,2]⟩,⟨[0],[2]⟩,⟨[0],[2]⟩,⟨[],[9]⟩]
    rules := [2]
    unit := unit
    count := ⟨n,n,Nat.le_refl n⟩ }
  each := []

#guard (flexible.minimizeGroupedTree sourceRule [aliases .path 2,aliases .asset 1] single memory
  [oneLight] [⟨memory,4⟩]).map Prod.snd == some 4
#guard (flexible.minimizeGroupedTree sourceRule [aliases .path 1] single memory).isNone
#guard (flexible.minimizeGroupedTree sourceRule [aliases .asset 2] single memory).isNone
#guard (flexible.minimizeGroupedTree sourceRule [aliases .path 0] single memory).map Prod.snd == some 3

example : ([plan,flexible,alternate].all fun p =>
    [paths,paths.reverse,single,otherSide,uneven,[[0],[]],[[]]].all fun ps =>
    [MountUnit.asset,.path].all fun unit =>
    (List.range 4).all fun n => compareGroups p ps (aliases unit n)) = true := by native_decide

end HierarchyGroupsTest
