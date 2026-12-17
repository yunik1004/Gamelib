import Gamelib.Presentation.Hierarchy.EditCost
import Gamelib.Presentation.Hierarchy.Optimization
import Gamelib.Presentation.Selection.Preferences

namespace Gamelib.AssetPlan

variable {I S D : Type} [DecidableEq S] [DecidableEq I] (plan : AssetPlan I (List S) D)
  [DecidableEq D]

variable (old : Hierarchy I S D) (cost : List S → Nat)

/-- Rebuild the target paths with the least cost of replacing existing assets.
The previous assembly must pass structural checks, but may violate the new plan. -/
def rebuild (paths : List (List S)) :
    Option (Hierarchy I S D × List (List S) × Nat) :=
  if Assembly.issues old = [] ∧
      missingPath? paths = none then
    (plan.prefer (old.prepareRetention paths).run cost paths).map fun (bs,changed,total) =>
      (Hierarchy.ofBindings paths bs,changed,total)
  else none

theorem rebuild_valid {paths : List (List S)} {next : Hierarchy I S D}
    {changed : List (List S)} {total : Nat}
    (hit : plan.rebuild old cost paths = some (next,changed,total)) :
    Assembly.issues old = [] ∧ plan.auditTree paths next = [] ∧
    changed = old.changes paths next ∧ total = (changed.map cost).sum ∧
    ∀ other, plan.auditTree paths other = [] →
      total ≤ ((old.changes paths other).map cost).sum := by
  rw [rebuild,Hierarchy.prepareRetention_eq] at hit
  split at hit
  case isFalse => contradiction
  rename_i checks
  obtain ⟨valid,indices⟩ := checks
  have closed := (missingPath?_eq_none paths).mp indices
  have spec := plan.prefer_spec old.retains cost paths
  cases h : plan.prefer old.retains cost paths with
  | none => simp [h] at hit
  | some result =>
    obtain ⟨bs,ms,n⟩ := result
    rw [h] at spec
    obtain ⟨ids,unique,fit,miss,score,best⟩ := spec
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    obtain ⟨conforms,all⟩ := plan.bindings_conform closed ids unique fit
    have resolved := ((Hierarchy.ofBindings paths bs).resolveSources_eq_iff paths bs).mpr ⟨fit.1,all⟩
    refine ⟨valid,(plan.auditTree_iff ..).mpr conforms,
      miss.trans (old.missed_eq_changes resolved),score,?_⟩
    intro other ok
    obtain ⟨_,_,_,_,_,_,ys,good,resolved⟩ := (plan.auditTree_iff ..).mp ok
    rw [← old.missed_eq_changes ((other.resolveSources_eq_iff _ _).mpr ⟨good.1,resolved⟩)]
    exact best ys good

theorem rebuild_iff (paths : List (List S)) :
    (plan.rebuild old cost paths).isSome ↔
      Assembly.issues old = [] ∧ ∃ next, plan.auditTree paths next = [] := by
  constructor
  · intro yes
    obtain ⟨⟨next,ms,n⟩,hit⟩ := Option.isSome_iff_exists.mp yes
    have ok := plan.rebuild_valid old cost hit
    exact ⟨ok.1,next,ok.2.1⟩
  · rintro ⟨valid,next,ok⟩
    obtain ⟨_,ids,unique,closed,_,_,bs,fit,_⟩ := (plan.auditTree_iff ..).mp ok
    have spec := plan.prefer_spec old.retains cost paths
    cases h : plan.prefer old.retains cost paths with
    | none =>
      rw [h] at spec
      exact (spec ⟨ids,unique,bs,fit⟩).elim
    | some result =>
      obtain ⟨ys,ms,n⟩ := result
      rw [rebuild,Hierarchy.prepareRetention_eq,ite_eq_left ⟨valid,(missingPath?_eq_none paths).mpr closed⟩,h]
      rfl

/-- Minimize replacement costs under count rules and hard budgets.
The final check sees the new assembly in target path order. -/
def rebuildWithin (paths : List (List S))
    (counts : List (Assignment.CountRule (List S × Asset I D)) := [])
    (limits : List (Assignment.Limit (List S × Asset I D)) := [])
    (accept : Hierarchy I S D → Bool := fun _ => true) :=
  if Assembly.issues old = [] then
    (plan.minimizeTree paths (old.prepareChangeCost cost paths) counts limits accept).map fun (next,total) =>
      (next,old.changes paths next,total)
  else none

theorem rebuildWithin_spec (paths : List (List S))
    (counts : List (Assignment.CountRule (List S × Asset I D)))
    (limits : List (Assignment.Limit (List S × Asset I D)))
    (accept : Hierarchy I S D → Bool) :
    let allowed := fun next =>
      plan.auditTree paths next = [] ∧ accept next ∧
      ∃ bs, plan.Fits paths bs ∧ next = Hierarchy.ofBindings paths bs ∧
        (∀ r ∈ counts, r.accepts bs) ∧ (∀ b ∈ limits, b.measure.score bs ≤ b.maximum)
    match plan.rebuildWithin old cost paths counts limits accept with
    | none => Assembly.issues old = [] → ∀ next, ¬ allowed next
    | some (next,changed,total) =>
      Assembly.issues old = [] ∧ allowed next ∧ changed = old.changes paths next ∧
      total = (changed.map cost).sum ∧
      ∀ other, allowed other → total ≤ ((old.changes paths other).map cost).sum := by
  intro allowed
  rw [rebuildWithin,Hierarchy.prepareChangeCost_eq]
  by_cases validOld : Assembly.issues old = []
  case neg =>
    rw [ite_eq_right validOld]
    exact fun h => (validOld h).elim
  rw [ite_eq_left validOld]
  have spec := plan.minimizeTree_spec paths (old.changeCost cost) counts limits accept
  cases hit : plan.minimizeTree paths (old.changeCost cost) counts limits accept <;>
    rw [hit] at spec
  · rintro _ next ⟨audit,ok,bs,fit,rfl,cs,ls⟩
    obtain ⟨_,ids,unique,closed,_⟩ := (plan.auditTree_iff ..).mp audit
    exact spec ⟨closed,ids,unique⟩ bs ⟨fit,cs,ls,ok⟩
  · rename_i result
    obtain ⟨next,total⟩ := result
    obtain ⟨valid,ok,⟨bs,⟨fit,cs,ls,_⟩,eq,score,resolves⟩,best⟩ := spec
    refine ⟨validOld,⟨(plan.auditTree_iff ..).mpr valid,ok,bs,fit,eq,cs,ls⟩,
      rfl,score.trans (plan.changeCost_eq old cost fit resolves),?_⟩
    rintro other ⟨audit,accepted,ys,good,rfl,countsOk,limitsOk⟩
    obtain ⟨_,ids,unique,closed,_⟩ := (plan.auditTree_iff ..).mp audit
    have all := (plan.bindings_conform closed ids unique good).2
    rw [← plan.changeCost_eq old cost good all]
    exact best ys ⟨good,countsOk,limitsOk,accepted⟩

variable (remove : List S → Nat)

structure RebuildResult (I S D : Type) where
  paths : List (List S)
  parts : Hierarchy I S D
  changed : List (List S)
  removed : List (List S)
  total : Nat
  deriving Repr

/-- Compare target layouts with separate prices for replacements and removals.
Ties favor the first layout. The old assembly must pass structural checks. -/
def rebuildLayouts (layouts : List (List (List S)))
    (counts : List (Assignment.CountRule (List S × Asset I D)) := [])
    (limits : List (Assignment.Limit (List S × Asset I D)) := [])
    (accept : Hierarchy I S D → Bool := fun _ => true) : Option (RebuildResult I S D) :=
  if Assembly.issues old = [] then
    (plan.minimizeTrees layouts (old.prepareEditCost cost remove layouts) counts limits accept).map
      fun (ps,next,total) => ⟨ps,next,old.changes ps next,old.removals ps,total⟩
  else none

theorem rebuildLayouts_spec (layouts : List (List (List S)))
    (counts : List (Assignment.CountRule (List S × Asset I D)))
    (limits : List (Assignment.Limit (List S × Asset I D)))
    (accept : Hierarchy I S D → Bool) :
    let allowed := fun ps next =>
      ps ∈ layouts ∧ plan.auditTree ps next = [] ∧ accept next ∧
      ∃ bs, plan.Fits ps bs ∧ next = Hierarchy.ofBindings ps bs ∧
        (∀ r ∈ counts, r.accepts bs) ∧ (∀ b ∈ limits, b.measure.score bs ≤ b.maximum)
    match plan.rebuildLayouts old cost remove layouts counts limits accept with
    | none => Assembly.issues old = [] → ∀ ps next, ¬ allowed ps next
    | some r =>
      Assembly.issues old = [] ∧ allowed r.paths r.parts ∧
      r.changed = old.changes r.paths r.parts ∧ r.removed = old.removals r.paths ∧
      r.total = (r.changed.map cost).sum + (r.removed.map remove).sum ∧
      ∀ ps other, allowed ps other → r.total ≤
        ((old.changes ps other).map cost).sum + ((old.removals ps).map remove).sum := by
  intro allowed
  rw [rebuildLayouts,Hierarchy.prepareEditCost_eq]
  by_cases validOld : Assembly.issues old = []
  case neg =>
    rw [ite_eq_right validOld]
    exact fun h => (validOld h).elim
  rw [ite_eq_left validOld]
  have spec := plan.minimizeTrees_spec (old.editCost cost remove) counts limits layouts accept
  cases hit : plan.minimizeTrees layouts (old.editCost cost remove) counts limits accept <;>
    rw [hit] at spec
  · rintro _ ps next ⟨mem,audit,ok,bs,fit,rfl,cs,ls⟩
    obtain ⟨_,ids,unique,closed,_⟩ := (plan.auditTree_iff ..).mp audit
    exact spec ps bs ⟨mem,closed,ids,unique,fit,cs,ls,ok⟩
  · rename_i result
    obtain ⟨ps,next,total⟩ := result
    obtain ⟨valid,ok,⟨bs,⟨mem,closed,ids,unique,fit,cs,ls,_⟩,rfl,score⟩,best⟩ := spec
    have all := (plan.bindings_conform closed ids unique fit).2
    refine ⟨validOld,⟨mem,(plan.auditTree_iff ..).mpr valid,ok,bs,fit,rfl,cs,ls⟩,
      rfl,rfl,score.trans (plan.editCost_eq old cost remove fit all),?_⟩
    rintro qs other ⟨m,audit,accepted,ys,good,rfl,countsOk,limitsOk⟩
    obtain ⟨_,ids',unique',closed',_⟩ := (plan.auditTree_iff ..).mp audit
    have resolved := (plan.bindings_conform closed' ids' unique' good).2
    rw [← plan.editCost_eq old cost remove good resolved]
    exact best qs ys ⟨m,closed',ids',unique',good,countsOk,limitsOk,accepted⟩

end Gamelib.AssetPlan
