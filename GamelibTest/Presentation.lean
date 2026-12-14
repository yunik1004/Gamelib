import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Sequence

namespace GamelibTest.Presentation
open Gamelib

private def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

private def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]
#guard dag.issues.isEmpty
#guard dag.needs 1 [1,1] (· == 3)
#guard (dag.resolve 1 [3]).isNone

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]
#guard loop.issues == [.cycle [2,3,2]]
private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]
#guard invalid.issues == [.duplicate 2, .occupied 1 0, .missing 1 0 3]

private def art : Asset Nat RGB := ⟨1,"base",⟨0,1,2⟩⟩
#guard (art.variant 2 (fun c => {c with red := 3})).content == ⟨3,1,2⟩
#guard art.content.red == 0

private def sequence : Sequence Nat Nat := ⟨[(1,2),(2,0)],3⟩
private def cues := sequence.fromTime 5
#guard cues.map Timed.atTime == [5,7,7]
#guard (cues.expand (fun v => [⟨3-v,v⟩])).map Timed.event == [1,3,2]

private def mounts : List (MountPath Nat Nat) :=
  [⟨1,[1,1]⟩,⟨1,[2]⟩,⟨1,[1,1]⟩,⟨1,[9]⟩]
private def single : MountQuota Nat Nat Nat :=
  { paths := mounts, rules := [3], count := ⟨1,1,by decide⟩ }
private def same (n : Nat) (asset : Asset Nat Nat) := asset.content == n
private def shared := {single with unit := MountUnit.asset}

#guard dag.mountCount same single == 2
#guard dag.mountCount same shared == 1
#guard dag.auditQuotas same [shared,single] ==
  [.count 1 2 [(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)]]
#guard dag.auditQuotas same [{single with paths := [], count := ⟨0,0,by decide⟩}] == []
#guard dag.auditQuotas same [{single with paths := [⟨1,[9]⟩]}, {single with paths := []}] ==
  [.count 0 0 [],.count 1 0 []]
#guard dag.auditQuotas same [{single with paths := [⟨1,[]⟩], rules := []}] == []
#guard loop.auditQuotas same [single] == [.invalid (.cycle [2,3,2])]
#guard invalid.auditQuotas same [] ==
  [.invalid (.duplicate 2),.invalid (.occupied 1 0),.invalid (.missing 1 0 3)]

-- Each asset satisfies one rule. Neither satisfies both.
#guard dag.auditQuotas same [{single with paths := [⟨1,[1]⟩,⟨1,[2]⟩], rules := [2,3]}] ==
  [.count 0 0 []]

-- Count the shared ID once, retain both paths, and explain the missing slot.
#guard (dag.explainQuota same shared).toOption == some
  ⟨1,0,0,[(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)],[.atPath 1 [9] (.missingSlot 1 9)]⟩
#guard (dag.explainQuota same single).toOption.any fun r =>
  r.actual == 2 && r.shortage == 0 && r.excess == 1
#guard (dag.explainQuota same {single with
    paths := [⟨1,[1]⟩,⟨1,[1]⟩,⟨1,[1,9]⟩,⟨8,[]⟩]
    rules := [1,3]
    count := ⟨2,3,by decide⟩}).toOption == some
  ⟨0,2,0,[],[.atPath 1 [1] (.rejected 2 1),.atPath 1 [1] (.rejected 2 3),
    .atPath 1 [1,9] (.missingSlot 2 9),.atPath 8 [] (.missingPart 8)]⟩
#guard match invalid.explainQuota same single with
  | .error errors => errors == invalid.issues
  | _ => false
#guard match loop.explainQuota same shared with
  | .error errors => errors == [.cycle [2,3,2]]
  | _ => false

-- Each slot is empty or refers to one of three shared assets.
private def compareCounts (code mask : Nat) :=
  let slots := [0,1,2]
  let choice := fun (slot : Nat) => code / 4^slot % 4
  let children := (slots.filter (fun slot => choice slot != 0)).map fun slot =>
    Mount.mk slot (choice slot)
  let parts : Assembly Nat Nat Nat := [node 0 children,node 1 [],node 2 [],node 3 []]
  let matchesId := fun (id : Nat) => id != 0 && mask.testBit (id-1)
  let accept := fun (_ : Nat) (a : Asset Nat Nat) => matchesId a.id
  let paths := slots.map fun slot => MountPath.mk 0 [slot]
  let q := {single with paths := paths ++ paths}
  let positions := slots.countP fun slot => matchesId (choice slot)
  let ids := [1,2,3].countP fun id => matchesId id && slots.any (fun slot => choice slot == id)
  let reasons : List (MountIssue Nat Nat Nat) := slots.filterMap fun slot =>
    let id := choice slot
    if id == 0 then some (.atPath 0 [slot] (.missingSlot 0 slot))
    else if matchesId id then none else some (.atPath 0 [slot] (.rejected id 3))
  let correct := fun (unit : MountUnit) (n : Nat) =>
    (parts.explainQuota accept {q with unit}).toOption.any fun r =>
      r.actual == n && r.shortage == 1-n && r.excess == n-1 && r.misses == reasons &&
      r.hits.length == positions
  correct .path positions && correct .asset ids &&
    parts.mountCountBy accept (fun _ => 0) q == positions &&
    parts.mountCountBy accept (fun _ => 0) {q with unit := .asset} == min 1 positions &&
    parts.mountCountBy accept id {q with unit := .asset} == ids &&
    parts.mountCount accept q == positions &&
    parts.mountCount accept {q with unit := .asset} == ids &&
    (parts.auditQuotas accept [q]).isEmpty == (positions == 1)

#guard (List.range 64).all fun code => (List.range 8).all (compareCounts code)

private def group : MountGroup Nat Nat Nat :=
  ⟨{single with paths := [⟨1,[1]⟩,⟨1,[2]⟩],rules := [2]},
   [⟨[],[2],some [1]⟩,⟨[1],[3],some []⟩]⟩

#guard dag.auditGroups same [group] == []
#guard dag.auditGroups same [{group with each := []}] == []
#guard loop.auditGroups same [group] == [.invalid (.cycle [2,3,2])]
#guard invalid.auditGroups same [] == invalid.issues.map MountGroupIssue.invalid
#guard dag.auditGroups same [group,{group with quota := shared}] ==
  [.detail 1 ⟨1,[1,1]⟩ 3 [] (.rejected 3 2),.detail 1 ⟨1,[1,1]⟩ 3 [1] (.missingSlot 3 1),
   .detail 1 ⟨1,[2]⟩ 3 [] (.rejected 3 2),.detail 1 ⟨1,[2]⟩ 3 [1] (.missingSlot 3 1)]
#guard dag.auditGroups same [{group with quota := single,each := [⟨[1],[],none⟩]}] ==
  [.count 0 2 [(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)],
   .detail 0 ⟨1,[1,1]⟩ 3 [1] (.missingSlot 3 1),.detail 0 ⟨1,[2]⟩ 3 [1] (.missingSlot 3 1)]
#guard dag.auditGroups same [{group with each := [⟨[],[],some []⟩]}] ==
  [.detail 0 ⟨1,[1]⟩ 2 [] (.unexpected 2 1 3)]
#guard dag.auditGroups same [{group with quota := {single with rules := [9]}}] == [.count 0 0 []]

-- Compare relative checks with full paths over every assignment to three slots.
private def compareDetails (code mask : Nat) :=
  let slots := [0,1,2]
  let choice := fun (s : Nat) => code / 4^s % 4
  let children := (slots.filter fun s => choice s != 0).map fun s => Mount.mk s (choice s)
  let parts : Assembly Nat Nat Nat :=
    [node 0 children,node 1 [⟨0,4⟩],node 2 [⟨0,5⟩],node 3 [],node 4 [],node 5 []]
  let accept := fun (rule : Nat) (a : Asset Nat Nat) =>
    if rule == 0 then mask.testBit (a.id-1) else a.id == rule
  let paths := slots.map fun s => MountPath.mk 0 [s]
  let quota := {single with paths := paths ++ paths, rules := [0], count := ⟨0,3,by decide⟩}
  let specs : List (MountSpec Nat Nat Nat) :=
    (slots.filter fun s => choice s != 0 && mask.testBit (choice s-1)).map
      fun s => ⟨0,[s,0],[4],some []⟩
  let errors := parts.auditGroups accept [⟨quota,[⟨[0],[4],some []⟩]⟩]
  (errors.map fun e => match e with
    | .detail _ a _ path failure => MountIssue.atPath a.root (a.path ++ path) failure
    | _ => .invalid (.duplicate 0)) == parts.audit accept specs

#guard (List.range 64).all fun code => (List.range 8).all (compareDetails code)

end GamelibTest.Presentation
