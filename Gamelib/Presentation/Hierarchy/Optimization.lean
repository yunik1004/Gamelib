import Gamelib.Presentation.Hierarchy.Basic
import Gamelib.Verification.Assignment.Optimization.Minimum

namespace Gamelib.AssetPlan

variable {I S D : Type} [DecidableEq S] [DecidableEq I] (plan : AssetPlan I (List S) D)
  [DecidableEq D]

section TreeCosts
variable (paths : List (List S)) (objective : Assignment.Objective (List S × Asset I D))
  (counts : List (Assignment.CountRule (List S × Asset I D)))
  (limits : List (Assignment.Limit (List S × Asset I D)))

/-- Choose the least costly nested assembly, including the root. Counts and
limits apply to path bindings. The final check sees the assembled instances. -/
def minimizeTree (counts : List (Assignment.CountRule (List S × Asset I D)) := [])
    (limits : List (Assignment.Limit (List S × Asset I D)) := [])
    (accept : Hierarchy I S D → Bool := fun _ => true) : Option (Hierarchy I S D × Nat) :=
  if missingPath? paths = none ∧
      (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup then
    (Assignment.minimizeWithin plan.compatible (paths.map plan.choices) counts limits objective
      (fun bs => accept (Hierarchy.ofBindings paths bs))).map fun (bs,total) =>
        (Hierarchy.ofBindings paths bs,total)
  else none

omit [DecidableEq D] in
theorem minimizeTree_spec (accept : Hierarchy I S D → Bool) :
    let valid := ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup
    let fits := fun bs => plan.Fits paths bs ∧ (∀ r ∈ counts, r.accepts bs) ∧
      (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧ accept (Hierarchy.ofBindings paths bs)
    match plan.minimizeTree paths objective counts limits accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,total) =>
      plan.Conforms paths parts ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = Hierarchy.ofBindings paths bs ∧ total = objective.score bs ∧
        ∀ b ∈ bs, parts.source b.1 = some b.2) ∧
      ∀ other, fits other → total ≤ objective.score other := by
  unfold minimizeTree
  dsimp only
  by_cases good : missingPath? paths = none ∧
      (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup
  case neg =>
    rw [ite_eq_right good]
    rw [missingPath?_eq_none] at good
    exact fun h => (good h).elim
  rw [ite_eq_left good]
  have spec := Assignment.minimizeWithin_spec plan.compatible (paths.map plan.choices) counts
    limits objective (fun bs => accept (Hierarchy.ofBindings paths bs))
  cases h : Assignment.minimizeWithin plan.compatible (paths.map plan.choices) counts limits
      objective (fun bs => accept (Hierarchy.ofBindings paths bs)) <;> rw [h] at spec
  · exact fun _ bs f => spec bs ⟨(plan.fits_iff ..).mpr f.1,f.2⟩
  · rename_i result
    obtain ⟨bs,total⟩ := result
    obtain ⟨⟨valid,countsOk,bounds,ok⟩,eq,best⟩ := spec
    have fit := (plan.fits_iff ..).mp valid
    obtain ⟨conforms,resolves⟩ := plan.bindings_conform ((missingPath?_eq_none _).mp good.1)
      good.2.1 good.2.2 fit
    exact ⟨conforms,ok,⟨bs,⟨fit,countsOk,bounds,ok⟩,rfl,eq,resolves⟩,
      fun other f => best other ⟨(plan.fits_iff ..).mpr f.1,f.2⟩⟩

theorem minimizeTree_audit {accept : Hierarchy I S D → Bool}
    {parts : Hierarchy I S D} {total : Nat}
    (hit : plan.minimizeTree paths objective counts limits accept = some (parts,total)) :
    plan.auditTree paths parts = [] := by
  have spec := plan.minimizeTree_spec paths objective counts limits accept
  rw [hit] at spec
  exact (plan.auditTree_iff ..).mpr spec.1

/-- Compare alternative path lists. Skip infeasible layouts and keep the
first layout on ties. The result includes its paths, instances and cost. -/
def minimizeTrees (layouts : List (List (List S)))
    (objective : Assignment.Objective (List S × Asset I D))
    (counts : List (Assignment.CountRule (List S × Asset I D)) := [])
    (limits : List (Assignment.Limit (List S × Asset I D)) := [])
    (accept : Hierarchy I S D → Bool := fun _ => true) :=
  (layouts.filterMap fun ps =>
    (plan.minimizeTree ps objective counts limits accept).map (Prod.mk ps)).minOn? (·.2.2)

omit [DecidableEq D] in
theorem minimizeTrees_spec (layouts : List (List (List S))) (accept : Hierarchy I S D → Bool) :
    let feasible := fun ps bs =>
      ps ∈ layouts ∧ ClosedPaths ps ∧ (plan.catalog.map Asset.id).Nodup ∧ ps.Nodup ∧
      plan.Fits ps bs ∧ (∀ r ∈ counts, r.accepts bs) ∧
      (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧ accept (Hierarchy.ofBindings ps bs)
    match plan.minimizeTrees layouts objective counts limits accept with
    | none => ∀ ps bs, ¬ feasible ps bs
    | some (ps,parts,total) =>
      plan.Conforms ps parts ∧ accept parts ∧
      (∃ bs, feasible ps bs ∧ parts = Hierarchy.ofBindings ps bs ∧ total = objective.score bs) ∧
      ∀ qs other, feasible qs other → total ≤ objective.score other := by
  intro feasible
  let results := layouts.filterMap fun ps =>
    (plan.minimizeTree ps objective counts limits accept).map (Prod.mk ps)
  have candidate (ps bs) (ok : feasible ps bs) :
      ∃ r ∈ results, r.2.2 ≤ objective.score bs := by
    obtain ⟨mem,closed,ids,unique,fit⟩ := ok
    have spec := plan.minimizeTree_spec ps objective counts limits accept
    cases h : plan.minimizeTree ps objective counts limits accept <;> rw [h] at spec
    · exact (spec ⟨closed,ids,unique⟩ bs fit).elim
    · rename_i winner
      exact ⟨(ps,winner),List.mem_filterMap.mpr ⟨ps,mem,by rw [h]; rfl⟩,spec.2.2.2 bs fit⟩
  let score := fun r : List (List S) × Hierarchy I S D × Nat => r.2.2
  unfold minimizeTrees
  cases hit : results.minOn? score with
  | none =>
    intro ps bs ok
    obtain ⟨r,m,_⟩ := candidate ps bs ok
    have someResult := List.isSome_minOn?_of_mem (f := score) m
    simp [hit] at someResult
  | some winner =>
    obtain ⟨ps,parts,total⟩ := winner
    obtain ⟨qs,mem,h⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
    obtain ⟨r,chosen,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    have spec := plan.minimizeTree_spec ps objective counts limits accept
    rw [chosen] at spec
    obtain ⟨conforms,ok,⟨bs,fit,partsEq,costEq,_⟩,_⟩ := spec
    refine ⟨conforms,ok,⟨bs,⟨mem,conforms.2.2.2.1,conforms.2.1,conforms.2.2.1,fit⟩,
      partsEq,costEq⟩,?_⟩
    intro other ws valid
    obtain ⟨w,m,le⟩ := candidate other ws valid
    have best := List.apply_get_minOn?_le_of_mem (f := score) m
    rw [Option.get_of_eq_some _ hit] at best
    exact Nat.le_trans best le

omit [DecidableEq D] in
theorem minimizeTrees_filter_canAssign (layouts : List (List (List S)))
    (accept : Hierarchy I S D → Bool) :
    plan.minimizeTrees (layouts.filter plan.canAssign) objective counts limits accept =
      plan.minimizeTrees layouts objective counts limits accept := by
  unfold minimizeTrees
  congr 1
  induction layouts with
  | nil => rfl
  | cons ps rest ih =>
    by_cases ok : plan.canAssign ps
    · rw [List.filter_cons_of_pos ok,List.filterMap_cons,List.filterMap_cons,ih]
    · have no : plan.minimizeTree ps objective counts limits accept = none := by
        have spec := plan.minimizeTree_spec ps objective counts limits accept
        cases h : plan.minimizeTree ps objective counts limits accept with
        | none => rfl
        | some result =>
          rw [h] at spec
          obtain ⟨valid,_,⟨bs,fit,_⟩,_⟩ := spec
          exact (ok ((plan.canAssign_iff ps).mpr
            ⟨valid.2.1,valid.2.2.1,bs,fit.1⟩)).elim
      rw [List.filter_cons_of_neg ok,List.filterMap_cons,no]
      exact ih

omit [DecidableEq D] in
theorem minimizeTrees_feasibleLayouts (required optional : List (List S))
    (accept : Hierarchy I S D → Bool) :
    plan.minimizeTrees (plan.feasibleLayouts required optional) objective counts limits accept =
      plan.minimizeTrees (pathLayouts required optional) objective counts limits accept := by
  rw [feasibleLayouts_eq,minimizeTrees_filter_canAssign]

end TreeCosts

end Gamelib.AssetPlan
