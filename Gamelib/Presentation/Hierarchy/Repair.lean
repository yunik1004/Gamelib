import Gamelib.Presentation.Hierarchy.Diagnosis
import Gamelib.Presentation.Hierarchy.Rebuild

namespace Gamelib.AssetPlan

structure LayoutRepair (I S D L : Type) where
  paths : List (List S)
  parts : Hierarchy I S D
  unmet : List L
  penalty : Nat
  score : Nat
  deriving Repr

variable {I S D R L : Type} [DecidableEq I] [DecidableEq S]
    (plan : AssetPlan I (List S) D) (test : R → Asset I D → Bool)
    (layouts : List (List (List S))) (rules : L → TreeRules I S D R)
    (cost : L → Nat) (required prefs : List L)
    (objective : Assignment.Objective (List S × Asset I D))
    (accept : Hierarchy I S D → Bool)

private def missedLabels := Preference.missed (fun l => (rules l).accepts test) prefs

private def atPenalty (paths : List (List S)) (n : Nat) : Option (LayoutRepair I S D L) :=
  (plan.minimizeGroupedTree test (required.flatMap fun l => (rules l).groups) paths objective
    (required.flatMap fun l => (rules l).counts)
    (required.flatMap fun l => (rules l).limits)
    (fun parts => accept parts && ((missedLabels test rules prefs parts).map cost).sum == n)).map
      fun (parts,total) => ⟨paths,parts,missedLabels test rules prefs parts,n,total⟩

private theorem atPenalty_spec (paths : List (List S)) (n : Nat) :
    let meets := fun p => plan.MeetsTreeRules test paths rules required accept p ∧
      ((missedLabels test rules prefs p).map cost).sum = n
    match plan.atPenalty test rules cost required prefs objective accept paths n with
    | none => ClosedPaths paths → (plan.catalog.map Asset.id).Nodup → paths.Nodup →
        ∀ p, ¬ meets p
    | some r => r.paths = paths ∧ plan.Conforms paths r.parts ∧ meets r.parts ∧
        r.unmet = missedLabels test rules prefs r.parts ∧ r.penalty = n ∧
        r.score = objective.score r.parts.bindings ∧
        ∀ p, meets p → r.score ≤ objective.score p.bindings := by
  intro meets
  let groups := required.flatMap fun l => (rules l).groups
  let counts := required.flatMap fun l => (rules l).counts
  let limits := required.flatMap fun l => (rules l).limits
  let check := fun p => accept p && ((missedLabels test rules prefs p).map cost).sum == n
  have fits (closed : ClosedPaths paths) (ids : (plan.catalog.map Asset.id).Nodup)
      (unique : paths.Nodup) (p) (hp : meets p) :
      ∃ bs, (plan.Fits paths bs ∧ (∀ r ∈ counts, r.accepts bs) ∧
        (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧
        Hierarchy.acceptsGroups test groups (Hierarchy.ofBindings paths bs) ∧
        check (Hierarchy.ofBindings paths bs)) ∧ p.bindings = bs := by
    obtain ⟨⟨bs,fit,rfl,ok,all⟩,score⟩ := hp
    refine ⟨bs,⟨fit,List.forall_mem_flatMap.mpr (fun l m => (all l m).2.1),
      List.forall_mem_flatMap.mpr (fun l m => (all l m).2.2),?_,by simp [check,ok,score]⟩,
      Hierarchy.bindings_ofBindings ..⟩
    exact (Hierarchy.acceptsGroups_iff ..).mpr ⟨(plan.bindings_conform closed ids unique fit).1.1,
      List.forall_mem_flatMap.mpr fun l m =>
        ((Hierarchy.acceptsGroups_iff ..).mp (all l m).1).2⟩
  have spec := plan.minimizeGroupedTree_spec test groups paths objective counts limits check
  unfold atPenalty
  cases h : plan.minimizeGroupedTree test groups paths objective counts limits check <;>
    rw [h] at spec
  · intro closed ids unique p hp
    obtain ⟨bs,valid,_⟩ := fits closed ids unique p hp
    exact spec ⟨closed,ids,unique⟩ bs valid
  · rename_i result
    obtain ⟨parts,total⟩ := result
    obtain ⟨valid,all,pass,⟨bs,⟨fit,ct,lt,_⟩,eq,price,_⟩,best⟩ := spec
    obtain ⟨clean,gs⟩ := (Hierarchy.acceptsGroups_iff ..).mp all
    simp only [check,Bool.and_eq_true,beq_iff_eq] at pass
    refine ⟨rfl,valid,⟨⟨bs,fit,eq,pass.1,?_⟩,pass.2⟩,rfl,rfl,?_,?_⟩
    · intro l m
      exact ⟨(Hierarchy.acceptsGroups_iff ..).mpr ⟨clean,List.forall_mem_flatMap.mp gs l m⟩,
        List.forall_mem_flatMap.mp ct l m,List.forall_mem_flatMap.mp lt l m⟩
    · change total = objective.score parts.bindings
      rw [eq,Hierarchy.bindings_ofBindings,price]
    · intro p hp
      obtain ⟨ys,good,e⟩ := fits valid.2.2.2.1 valid.2.1 valid.2.2.1 p hp
      rw [e]
      exact best ys good

private def penalties :=
  layouts.filterMap fun ps => (plan.repairTree test ps rules cost required prefs accept).map
    fun r => (ps,r.2.2)

/-- Minimize missed preference cost across layouts, then the secondary objective.
When both scores tie, keep the first layout in the input. -/
def repairLayouts (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (LayoutRepair I S D L) := do
  let candidates := plan.penalties test layouts rules cost required prefs accept
  let n ← (candidates.map Prod.snd).min?
  let tied := candidates.filter fun c => c.2 == n
  (tied.filterMap fun c =>
    plan.atPenalty test rules cost required prefs objective accept c.1 n).minOn? LayoutRepair.score

theorem repairLayouts_spec :
    let allowed := fun ps p => ps ∈ layouts ∧ plan.Conforms ps p ∧
      plan.MeetsTreeRules test ps rules required accept p
    let missed := Preference.missed (fun l => (rules l).accepts test) prefs
    let penalty := fun p => ((missed p).map cost).sum
    match plan.repairLayouts test layouts rules cost required prefs objective accept with
    | none => ∀ ps p, ¬ allowed ps p
    | some r =>
      allowed r.paths r.parts ∧ r.unmet = missed r.parts ∧
      r.penalty = (r.unmet.map cost).sum ∧ r.score = objective.score r.parts.bindings ∧
      ∀ ps p, allowed ps p → r.penalty ≤ penalty p ∧
        (r.penalty = penalty p → r.score ≤ objective.score p.bindings) := by
  intro allowed missed penalty
  let candidates := plan.penalties test layouts rules cost required prefs accept
  have lower (ps p) (ok : allowed ps p) :
      ∃ k, (ps,k) ∈ candidates ∧ k ≤ penalty p := by
    obtain ⟨m,valid,hp⟩ := ok
    have spec := plan.repairTree_spec test ps rules accept cost required prefs
    cases h : plan.repairTree test ps rules cost required prefs accept <;> rw [h] at spec
    · exact (spec ⟨valid.2.2.2.1,valid.2.1,valid.2.2.1⟩ p hp).elim
    · rename_i result
      obtain ⟨parts,unmet,total⟩ := result
      exact ⟨total,List.mem_filterMap.mpr ⟨ps,m,by rw [h]; rfl⟩,spec.2.2.2.2 p hp⟩
  unfold repairLayouts
  dsimp only [Option.bind_eq_bind]
  cases hmin : (candidates.map Prod.snd).min? with
  | none =>
    intro ps p ok
    obtain ⟨k,m,_⟩ := lower ps p ok
    have hit : k ∈ candidates.map Prod.snd := List.mem_map.mpr ⟨_,m,rfl⟩
    rw [List.min?_eq_none_iff.mp hmin] at hit
    contradiction
  | some n =>
    obtain ⟨existsMin,least⟩ := List.min?_eq_some_iff.mp hmin
    let tied := candidates.filter fun c => c.2 == n
    let attempt := fun c : List (List S) × Nat =>
      plan.atPenalty test rules cost required prefs objective accept c.1 n
    let results := tied.filterMap attempt
    have candidate (ps p) (ok : allowed ps p) (eq : n = penalty p) :
        ∃ r ∈ results, r.score ≤ objective.score p.bindings := by
      obtain ⟨k,m,le⟩ := lower ps p ok
      have same := Nat.le_antisymm (eq ▸ le : k ≤ n)
        (least k (List.mem_map.mpr ⟨_,m,rfl⟩))
      have mem : (ps,k) ∈ tied := List.mem_filter.mpr ⟨m,beq_iff_eq.mpr same⟩
      have spec := plan.atPenalty_spec test rules cost required prefs objective accept ps n
      cases hit : plan.atPenalty test rules cost required prefs objective accept ps n <;>
        rw [hit] at spec
      · have valid := ok.2.1
        exact (spec valid.2.2.2.1 valid.2.1 valid.2.2.1 p ⟨ok.2.2,eq.symm⟩).elim
      · exact ⟨_,List.mem_filterMap.mpr ⟨_,mem,hit⟩,spec.2.2.2.2.2.2 p ⟨ok.2.2,eq.symm⟩⟩
    simp only [Option.bind_some]
    cases hit : results.minOn? LayoutRepair.score with
    | none =>
      obtain ⟨⟨ps,k⟩,m,rfl⟩ := List.mem_map.mp existsMin
      obtain ⟨qs,mem,h⟩ := List.mem_filterMap.mp m
      obtain ⟨⟨p,unmet,total⟩,chosen,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      have spec := plan.repairTree_spec test ps rules accept cost required prefs
      rw [chosen] at spec
      obtain ⟨valid,ok,rfl,rfl,_⟩ := spec
      obtain ⟨r,mr,_⟩ := candidate ps p ⟨mem,valid,ok⟩ rfl
      have found := List.isSome_minOn?_of_mem (f := LayoutRepair.score) mr
      simp [hit] at found
    | some r =>
      obtain ⟨⟨ps,k⟩,mem,chosen⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
      obtain ⟨qs,m,h⟩ := List.mem_filterMap.mp (List.mem_filter.mp mem).1
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      have spec := plan.atPenalty_spec test rules cost required prefs objective accept ps n
      change plan.atPenalty test rules cost required prefs objective accept ps n = some r at chosen
      rw [chosen] at spec
      obtain ⟨rfl,valid,⟨ok,price⟩,unmet,total,score,_⟩ := spec
      refine ⟨⟨m,valid,ok⟩,unmet,by rw [total,unmet,price],score,?_⟩
      intro ps p hp
      rw [total]
      obtain ⟨k,mk,le⟩ := lower ps p hp
      refine ⟨Nat.le_trans (least k (List.mem_map.mpr ⟨_,mk,rfl⟩)) le,?_⟩
      intro eq
      obtain ⟨other,mo,less⟩ := candidate ps p hp eq
      have best := List.apply_get_minOn?_le_of_mem (f := LayoutRepair.score) mo
      rw [Option.get_of_eq_some _ hit] at best
      exact Nat.le_trans best less

variable [DecidableEq D] (old : Hierarchy I S D) (change remove : List S → Nat)

/-- Among repairs with the lowest preference penalty, minimize the price of
replacements, additions and removals relative to a structurally valid assembly. -/
def repairRebuild (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (RebuildResult I S D × List L × Nat) :=
  if Assembly.issues old = [] then
    (plan.repairLayouts test layouts rules cost required prefs (old.editCost change remove)
      accept).map fun r =>
        (⟨r.paths,r.parts,old.changes r.paths r.parts,old.removals r.paths,r.score⟩,
          r.unmet,r.penalty)
  else none

theorem repairRebuild_spec :
    let allowed := fun ps p => ps ∈ layouts ∧ plan.Conforms ps p ∧
      plan.MeetsTreeRules test ps rules required accept p
    let missed := Preference.missed (fun l => (rules l).accepts test) prefs
    let penalty := fun p => ((missed p).map cost).sum
    match plan.repairRebuild test layouts rules cost required prefs old change remove accept with
    | none => Assembly.issues old = [] → ∀ ps p, ¬ allowed ps p
    | some (r,unmet,total) =>
      Assembly.issues old = [] ∧ allowed r.paths r.parts ∧ unmet = missed r.parts ∧
      total = (unmet.map cost).sum ∧ r.changed = old.changes r.paths r.parts ∧
      r.removed = old.removals r.paths ∧
      r.total = (r.changed.map change).sum + (r.removed.map remove).sum ∧
      ∀ ps p, allowed ps p → total ≤ penalty p ∧
        (total = penalty p → r.total ≤
          ((old.changes ps p).map change).sum + ((old.removals ps).map remove).sum) := by
  intro allowed missed penalty
  unfold repairRebuild
  by_cases clean : Assembly.issues old = []
  case neg =>
    rw [ite_eq_right clean]
    exact fun h => (clean h).elim
  rw [ite_eq_left clean]
  have price (ps p) (ok : allowed ps p) : (old.editCost change remove).score p.bindings =
      ((old.changes ps p).map change).sum + ((old.removals ps).map remove).sum := by
    obtain ⟨_,⟨_,ids,unique,closed,_⟩,bs,fit,rfl,_⟩ := ok
    rw [Hierarchy.bindings_ofBindings]
    exact plan.editCost_eq old change remove fit (plan.bindings_conform closed ids unique fit).2
  have spec := plan.repairLayouts_spec test layouts rules cost required prefs
    (old.editCost change remove) accept
  cases hit : plan.repairLayouts test layouts rules cost required prefs (old.editCost change remove)
      accept <;> rw [hit] at spec
  · exact fun _ => spec
  · rename_i r
    obtain ⟨valid,unmet,total,score,best⟩ := spec
    refine ⟨clean,valid,unmet,total,rfl,rfl,score.trans (price _ _ valid),?_⟩
    intro ps p ok
    rw [← price ps p ok]
    exact best ps p ok

end Gamelib.AssetPlan
