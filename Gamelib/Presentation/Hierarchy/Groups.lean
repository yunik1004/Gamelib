import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Hierarchy.Optimization
import Gamelib.Verification.Assignment.Shared

namespace Gamelib.AssetPlan

variable {I S D R : Type} [DecidableEq S]
    (plan : AssetPlan I (List S) D) (test : R → Asset I D → Bool)
    (groups : List (MountGroup (List S) S R))

private def detailRules (p q : List S) (a b : Asset I D) :=
  groups.all fun g =>
    if g.quota.paths.any (fun m => m.root ++ m.path == p) &&
        g.quota.rules.all (fun r => test r a) then
      g.each.all fun d => if p ++ d.path == q then d.rules.all (fun r => test r b) else true
    else true

/-- Check detail rules on the selected asset and its descendants during assignment.
Keep the final group check for counts, missing paths and allowed slots. -/
def screenGroups : AssetPlan I (List S) D where
  catalog := plan.catalog
  eligible p a := plan.eligible p a && detailRules test groups p p a a
  relates p q a b := plan.relates p q a b && detailRules test groups p q a b

variable [DecidableEq I] {paths : List (List S)} {bs : List (List S × Asset I D)}

private theorem detailRules_of_accepts (closed : ClosedPaths paths) (unique : paths.Nodup)
    (keys : bs.map Prod.fst = paths)
    (ok : Hierarchy.acceptsGroups test groups (Hierarchy.ofBindings paths bs))
    {a b : List S × Asset I D} (ma : a ∈ bs) (mb : b ∈ bs) :
    detailRules test groups a.1 b.1 a.2 b.2 := by
  let parts := Hierarchy.ofBindings paths bs
  let check := fun r (v : Asset (List S) (Asset I D)) => test r v.content
  have valid : Assembly.auditGroupsBy parts check parts.sourceId groups = [] :=
    List.isEmpty_iff.mp ok
  apply List.all_eq_true.mpr
  intro g mg
  split
  · rename_i selected
    rw [Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at selected
    obtain ⟨⟨m,mem,loc⟩,pass⟩ := selected
    have anchor := Hierarchy.resolve_binding closed unique keys ma (eq_of_beq loc)
    have hit : (m,a.1) ∈ Assembly.matchingMounts parts check g.quota :=
      (Assembly.mem_matchingMounts ..).mpr ⟨mem,_,anchor,rfl,pass⟩
    apply List.all_eq_true.mpr
    intro d md
    split
    · rename_i eq
      obtain ⟨v,found,rules⟩ := Assembly.auditGroupsBy_resolves parts check parts.sourceId
        valid mg hit md
      have same := Hierarchy.resolve_binding closed unique keys mb (eq_of_beq eq)
      change Assembly.resolve parts a.1 d.path = _ at same
      rw [same] at found
      cases found
      exact List.all_eq_true.mpr rules
    · rfl
  · rfl

omit [DecidableEq I] in
theorem fits_of_screenGroups (fit : (plan.screenGroups test groups).Fits paths bs) :
    plan.Fits paths bs := by
  obtain ⟨keys,good,pairs⟩ := fit
  simp only [screenGroups,Bool.and_eq_true] at good pairs
  exact ⟨keys,fun b m => ⟨(good b m).1,(good b m).2.1⟩,pairs.imp fun h => ⟨h.1.1,h.2.1⟩⟩

theorem screenGroups_iff (closed : ClosedPaths paths) (unique : paths.Nodup)
    (ok : Hierarchy.acceptsGroups test groups (Hierarchy.ofBindings paths bs)) :
    (plan.screenGroups test groups).Fits paths bs ↔ plan.Fits paths bs := by
  refine ⟨plan.fits_of_screenGroups test groups,?_⟩
  rintro ⟨keys,good,pairs⟩
  simp only [Fits,screenGroups,Bool.and_eq_true]
  refine ⟨keys,fun b m => ⟨(good b m).1,(good b m).2,
    detailRules_of_accepts test groups closed unique keys ok m m⟩,?_⟩
  exact pairs.imp_of_mem fun ma mb h =>
    ⟨⟨h.1,detailRules_of_accepts test groups closed unique keys ok ma mb⟩,
     ⟨h.2,detailRules_of_accepts test groups closed unique keys ok mb ma⟩⟩

private def blockedMounts (paths : List (List S)) :=
  groups.flatMap fun g => g.quota.paths.filterMap fun m =>
    let p := m.root ++ m.path
    if g.each.all (fun d => Hierarchy.fitsMount paths (p ++ d.path) d.allowedSlots)
    then none else some (p,g.quota.rules)

/-- For one fixed layout, also exclude candidates whose group requires a missing
path or forbids an occupied slot. Recompute the screen when the layout changes. -/
def screenLayout (paths : List (List S)) : AssetPlan I (List S) D :=
  let blocked := blockedMounts groups paths
  let screened := plan.screenGroups test groups
  { screened with
    eligible := fun p a => screened.eligible p a &&
      blocked.all (fun b => !(b.1 == p && b.2.all (fun r => test r a))) }

omit [DecidableEq I] in
theorem fits_of_screenLayout (fit : (plan.screenLayout test groups paths).Fits paths bs) :
    plan.Fits paths bs := by
  apply plan.fits_of_screenGroups test groups
  obtain ⟨keys,good,pairs⟩ := fit
  simp only [screenLayout,Bool.and_eq_true] at good
  exact ⟨keys,fun b m => ⟨(good b m).1,(good b m).2.1⟩,pairs⟩

theorem screenLayout_iff (closed : ClosedPaths paths) (unique : paths.Nodup)
    (ok : Hierarchy.acceptsGroups test groups (Hierarchy.ofBindings paths bs)) :
    (plan.screenLayout test groups paths).Fits paths bs ↔ plan.Fits paths bs := by
  refine ⟨plan.fits_of_screenLayout test groups,fun fit => ?_⟩
  obtain ⟨keys,good,pairs⟩ := (plan.screenGroups_iff test groups closed unique ok).mpr fit
  refine ⟨keys,?_,pairs⟩
  intro b mb
  refine ⟨(good b mb).1,?_⟩
  simp only [screenLayout,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
  refine ⟨(good b mb).2,?_⟩
  intro bad mem
  obtain ⟨g,mg,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨m,mm,fail⟩ := List.mem_filterMap.mp inside
  dsimp only at fail
  split at fail
  · contradiction
  · rename_i blocked
    cases fail
    apply Bool.eq_false_iff.mpr
    intro selected
    rw [Bool.and_eq_true,List.all_eq_true] at selected
    have anchor := Hierarchy.resolve_binding closed unique keys mb (eq_of_beq selected.1)
    have group := ((Hierarchy.acceptsGroups_iff ..).mp ok).2 g mg
    apply blocked
    apply List.all_eq_true.mpr
    intro d md
    have meets := group.2 m mm _ anchor selected.2 d md
    simpa only [MountDetail.atPath,List.append_assoc] using Hierarchy.fitsMount_of_meets keys meets

section Quotas

variable (q : MountQuota (List S) S R)

private def matchedPaths (b : List S × Asset I D) :=
  if q.rules.all (fun r => test r b.2) then
    q.paths.filter fun p => p.root ++ p.path == b.1
  else []

private def matchedIds (b : List S × Asset I D) :=
  if (matchedPaths test q b).isEmpty then [] else [some b.2.id]

omit [DecidableEq I] in
private theorem hit_iff (closed : ClosedPaths paths) (unique : paths.Nodup)
    (keys : bs.map Prod.fst = paths) (p : MountPath (List S) S) (id : List S) :
    (p,id) ∈ Assembly.matchingMounts (Hierarchy.ofBindings paths bs)
      (fun r a => test r a.content) q ↔
      ∃ b ∈ bs, p ∈ matchedPaths test q b ∧ b.1 = id := by
  rw [Assembly.mem_matchingMounts]
  constructor
  · rintro ⟨mem,a,hit,rfl,pass⟩
    obtain ⟨b,m,eq,rfl⟩ := Hierarchy.binding_of_resolve hit
    refine ⟨b,m,?_,rfl⟩
    have ok : q.rules.all (fun r => test r b.2) := List.all_eq_true.mpr pass
    simp [matchedPaths,ok,mem,eq]
  · rintro ⟨b,m,h,rfl⟩
    unfold matchedPaths at h
    split at h
    · rename_i pass
      obtain ⟨mem,eq⟩ := List.mem_filter.mp h
      exact ⟨mem,_,Hierarchy.resolve_binding closed unique keys m (eq_of_beq eq),rfl,
        List.all_eq_true.mp pass⟩
    · contradiction

/-- Compile a quota into a distinct-key limit for the assignment solver.
Different root and path pairs can resolve to the same instance. -/
def quotaLimit : Assignment.Limit (List S × Asset I D) :=
  match q.unit with
  | .path => .distinct (matchedPaths test q) q.count
  | .asset => .distinct (matchedIds test q) q.count

theorem quotaLimit_iff (closed : ClosedPaths paths) (unique : paths.Nodup)
    (keys : bs.map Prod.fst = paths) :
    let parts := Hierarchy.ofBindings paths bs
    (quotaLimit test q).measure.score bs ≤ (quotaLimit test q).maximum ↔
      q.count.contains (Assembly.mountCountBy parts (fun r a => test r a.content) parts.sourceId q) := by
  let parts := Hierarchy.ofBindings paths bs
  let check := fun r (a : Asset (List S) (Asset I D)) => test r a.content
  let hits := Assembly.matchingMounts parts check q
  have same (p id) : (p,id) ∈ hits ↔ ∃ b ∈ bs, p ∈ matchedPaths test q b ∧ b.1 = id :=
    hit_iff test q closed unique keys p id
  dsimp only
  rw [Assembly.mountCountBy_eq]
  unfold quotaLimit
  cases unit : q.unit <;> dsimp only <;> rw [Assignment.Limit.distinct_iff]
  · have perm : (Assignment.sharedKeys (matchedPaths test q) bs).Perm (hits.map Prod.fst) := by
      apply (List.perm_ext_iff_of_nodup (eraseDups_nodup _)
        (Assembly.matchingMounts_nodup parts check q)).mpr
      intro p
      rw [List.mem_eraseDups,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨b,m,h⟩
        exact ⟨(p,b.1),(same ..).mpr ⟨b,m,h,rfl⟩,rfl⟩
      · rintro ⟨⟨p,id⟩,hit,rfl⟩
        obtain ⟨b,m,h,_⟩ := (same ..).mp hit
        exact ⟨b,m,h⟩
    rw [perm.length_eq,List.length_map]
  · letI : BEq (Option I) := instBEqOfDecidableEq
    have perm : (Assignment.sharedKeys (matchedIds test q) bs).Perm
        (hits.map (parts.sourceId ∘ Prod.snd)).eraseDups := by
      apply (List.perm_ext_iff_of_nodup (eraseDups_nodup _) (eraseDups_nodup _)).mpr
      intro k
      rw [List.mem_eraseDups,List.mem_flatMap,List.mem_eraseDups,List.mem_map]
      have source (b : List S × Asset I D) (m : b ∈ bs) :
          parts.sourceId b.1 = some b.2.id :=
        parts.sourceId_of_resolve (Hierarchy.resolve_binding closed unique keys m
          (List.nil_append b.1))
      constructor
      · rintro ⟨b,m,h⟩
        unfold matchedIds at h
        split at h
        · contradiction
        · rename_i nonempty
          obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil (matchedPaths test q b) (fun e => nonempty (by simp [e]))
          cases List.mem_singleton.mp h
          exact ⟨(p,b.1),(same ..).mpr ⟨b,m,hp,rfl⟩,source b m⟩
      · rintro ⟨⟨p,id⟩,hit,rfl⟩
        obtain ⟨b,m,h,rfl⟩ := (same ..).mp hit
        refine ⟨b,m,?_⟩
        have ne := List.ne_nil_of_mem h
        simp [matchedIds,source b m,List.isEmpty_iff,ne]
    rw [perm.length_eq]

/-- Additional limits for any solver over path bindings. -/
def groupLimits := groups.map fun g => quotaLimit test g.quota

theorem groupLimits_of_accepts (closed : ClosedPaths paths) (unique : paths.Nodup)
    (keys : bs.map Prod.fst = paths)
    (ok : Hierarchy.acceptsGroups test groups (Hierarchy.ofBindings paths bs)) :
    ∀ b ∈ groupLimits test groups, b.measure.score bs ≤ b.maximum := by
  rw [groupLimits,List.forall_mem_map]
  intro g mg
  exact (quotaLimit_iff test g.quota closed unique keys).mpr
    (((Hierarchy.acceptsGroups_iff ..).mp ok).2 g mg).1

end Quotas

variable (paths : List (List S)) (objective : Assignment.Objective (List S × Asset I D))
  (counts : List (Assignment.CountRule (List S × Asset I D)))
  (limits : List (Assignment.Limit (List S × Asset I D)))

/-- Screen partial assignments and check all group constraints on the finished tree. -/
def minimizeGroupedTree (counts : List (Assignment.CountRule (List S × Asset I D)) := [])
    (limits : List (Assignment.Limit (List S × Asset I D)) := [])
    (accept : Hierarchy I S D → Bool := fun _ => true) :=
  (plan.screenLayout test groups paths).minimizeTree paths objective counts
    (limits ++ groupLimits test groups) (fun parts => Hierarchy.acceptsGroups test groups parts && accept parts)

theorem minimizeGroupedTree_spec (accept : Hierarchy I S D → Bool) :
    let valid := ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup
    let fits := fun bs => plan.Fits paths bs ∧ (∀ r ∈ counts, r.accepts bs) ∧
      (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧
      Hierarchy.acceptsGroups test groups (Hierarchy.ofBindings paths bs) ∧
      accept (Hierarchy.ofBindings paths bs)
    match plan.minimizeGroupedTree test groups paths objective counts limits accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,total) =>
      plan.Conforms paths parts ∧ Hierarchy.acceptsGroups test groups parts ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = Hierarchy.ofBindings paths bs ∧ total = objective.score bs ∧
        ∀ b ∈ bs, parts.source b.1 = some b.2) ∧
      ∀ other, fits other → total ≤ objective.score other := by
  unfold minimizeGroupedTree
  dsimp only
  let check := fun parts => Hierarchy.acceptsGroups test groups parts && accept parts
  have spec := (plan.screenLayout test groups paths).minimizeTree_spec paths objective counts
      (limits ++ groupLimits test groups) check
  cases h : (plan.screenLayout test groups paths).minimizeTree paths objective counts
      (limits ++ groupLimits test groups) check <;>
    rw [h] at spec
  · intro v bs f
    apply spec v bs
    simp only [check,Bool.and_eq_true,List.forall_mem_append]
    exact ⟨(plan.screenLayout_iff test groups v.1 v.2.2 f.2.2.2.1).mpr f.1,f.2.1,
      ⟨f.2.2.1,groupLimits_of_accepts test groups v.1 v.2.2 f.1.1 f.2.2.2.1⟩,f.2.2.2⟩
  · rename_i result
    obtain ⟨parts,total⟩ := result
    obtain ⟨⟨_,ids,unique,closed,_,_,_⟩,accepted,⟨bs,⟨fit,ct,lt,ch⟩,eq,price,src⟩,best⟩ := spec
    have original := plan.fits_of_screenLayout test groups fit
    have conforms := (plan.bindings_conform closed ids unique original).1
    rw [← eq] at conforms
    simp only [check,Bool.and_eq_true] at accepted ch
    rw [List.forall_mem_append] at lt
    refine ⟨conforms,accepted.1,accepted.2,⟨bs,⟨original,ct,lt.1,ch⟩,eq,price,src⟩,?_⟩
    intro other f
    apply best other
    simp only [check,Bool.and_eq_true,List.forall_mem_append]
    exact ⟨(plan.screenLayout_iff test groups closed unique f.2.2.2.1).mpr f.1,f.2.1,
      ⟨f.2.2.1,groupLimits_of_accepts test groups closed unique f.1.1 f.2.2.2.1⟩,f.2.2.2⟩

end Gamelib.AssetPlan
