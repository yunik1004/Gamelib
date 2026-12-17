import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Presentation.Assembly.Variants

namespace GamelibTest.PresentationRequirements
open Gamelib

private def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

private def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]

private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]

private def same (n : Nat) (asset : Asset Nat Nat) := asset.content == n

private def uniform (variant slot : Nat) : MountSpec Nat Nat Nat :=
  if slot == 0 then ⟨1,[],[1],none⟩ else ⟨1,[slot],[variant],none⟩

#guard dag.matchVariants same [2,3] uniform [0,1,2] == .conflict [1,2]
#guard dag.matchVariants same [2,3,2] uniform [1] == .matches [2,2]
#guard dag.matchVariants same [3,2] uniform [] == .matches [3,2]
#guard dag.matchVariants same [] uniform [] == .noVariants
#guard dag.matchVariants same [2,3] uniform [9] == .conflict [9]
#guard invalid.matchVariants same [] uniform [] == .invalid invalid.issues

-- Each bit selects one allowed (variant, requirement) pair.
private def variantCheck (mask : Nat) :=
  let ids := [0,1,2]
  let allowed := fun v a => mask.testBit (3*v+a)
  let spec := fun v a => MountSpec.mk 1 ([] : List Nat) [if allowed v a then 1 else 0] none
  let viable := fun (items : List Nat) => ids.filter fun v => items.all (allowed v)
  match dag.matchVariants same ids spec ids with
  | .matches vs => !vs.isEmpty && vs == viable ids
  | .conflict core => (viable core).isEmpty && !core.isEmpty &&
      core.all fun a => !(viable (core.erase a)).isEmpty
  | _ => false

example : (List.range 512).all variantCheck = true := by native_decide

private def prefer := dag.preferVariants same [2,3] uniform
#guard prefer [0] [1,2] (fun _ a => a) ==
  .matches [⟨3,[(1,[.atPath 1 [1] (.rejected 2 3)])],1⟩]
#guard prefer [1,2] [] (fun _ _ => 0) == .conflict [1,2]
#guard prefer [1] [2,2] (fun _ _ => 3) ==
  .matches [⟨2,List.replicate 2 (2,[.atPath 1 [2] (.rejected 3 2)]),6⟩]
#guard invalid.preferVariants same [2] uniform [] [] (fun _ _ => 0) == .invalid invalid.issues
#guard dag.preferVariants same [] uniform [] [] (fun _ _ => 0) == .noVariants
#guard dag.preferVariants same [3] (fun v a => {uniform v a with rules := [4,5]})
    [] [1] (fun _ _ => 7) ==
  .matches [⟨3,[(1,[.atPath 1 [1] (.rejected 2 4),.atPath 1 [1] (.rejected 2 5)])],7⟩]

private def checkPrices (mask requiredMask : Nat) :=
  let ids := [0,1,2]
  let allowed := fun v a => mask.testBit (3*v+a)
  let spec := fun v a => MountSpec.mk 1 ([] : List Nat) [if allowed v a then 1 else 0] none
  let hard := ids.filter requiredMask.testBit
  let prefs := ids.filter fun a => !requiredMask.testBit a
  let eligible := ids.filter fun v => hard.all (allowed v)
  let price := fun v a : Nat => (v+2*a)%4
  let misses := fun v => prefs.filter fun a => !allowed v a
  let cost := fun v => ((misses v).map (price v)).sum
  let best := eligible.filter fun v => eligible.all fun u => cost v ≤ cost u
  match dag.preferVariants same ids spec hard prefs price with
  | .matches rows => rows.map Assembly.VariantReport.variant == best && rows.all fun r =>
      r.cost == cost r.variant && r.misses.map Prod.fst == misses r.variant
  | .conflict _ => eligible.isEmpty
  | _ => false

example : ((List.range 512).all fun mask => (List.range 8).all (checkPrices mask)) = true :=
  by native_decide

private def mounts : List (MountPath Nat Nat) :=
  [⟨1,[1,1]⟩,⟨1,[2]⟩,⟨1,[1,1]⟩,⟨1,[9]⟩]
private def single : MountQuota Nat Nat Nat :=
  { paths := mounts, rules := [3], count := ⟨1,1,by decide⟩ }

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

#guard loop.auditQuotasBy same (fun _ => 0) [single] == [.invalid (.cycle [2,3,2])]
#guard match invalid.explainQuotaBy same (fun _ => 0) single with
  | .error errors => errors == invalid.issues
  | .ok _ => false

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
  let family := fun (i : Nat) => i % 2
  let families := [0,1].countP fun k => slots.any fun slot =>
    matchesId (choice slot) && family (choice slot) == k
  let byFamily := fun (unit : MountUnit) (n : Nat) =>
    let spec := {q with unit}
    let hits := parts.matchingMounts accept spec
    parts.auditQuotasBy accept family [spec] == (if n == 1 then [] else [.count 0 n hits]) &&
    (parts.explainQuotaBy accept family spec).toOption.any fun r =>
      r.actual == n && r.shortage == 1-n && r.excess == n-1 &&
      r.hits == hits && r.misses == reasons
  byFamily .path positions && byFamily .asset families &&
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

end GamelibTest.PresentationRequirements
