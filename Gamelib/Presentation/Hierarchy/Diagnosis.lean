import Gamelib.Presentation.Hierarchy.Groups
import Gamelib.Verification.Repair

namespace Gamelib.AssetPlan

/-- Constraints that the designer wants to keep or remove together. -/
structure TreeRules (I S D R : Type) where
  groups : List (MountGroup (List S) S R) := []
  counts : List (Assignment.CountRule (List S × Asset I D)) := []
  limits : List (Assignment.Limit (List S × Asset I D)) := []

inductive TreeDiagnosis (I S D L : Type) where
  | missingPath (path : List S)
  | duplicateIds
  | duplicatePaths
  | built (parts : Hierarchy I S D)
  | impossible
  | conflict (labels : List L)

variable {I S D R L : Type} [DecidableEq S] [DecidableEq I]
  (plan : AssetPlan I (List S) D) (test : R → Asset I D → Bool)
  (paths : List (List S)) (rules : L → TreeRules I S D R) (labels : List L)
  (accept : Hierarchy I S D → Bool)

/-- A witness uses the caller's original catalog, paths and final check. -/
def MeetsTreeRules (parts : Hierarchy I S D) : Prop :=
  ∃ bs, plan.Fits paths bs ∧ parts = Hierarchy.ofBindings paths bs ∧ accept parts ∧
    ∀ l ∈ labels, Hierarchy.acceptsGroups test (rules l).groups parts ∧
      (∀ r ∈ (rules l).counts, r.accepts bs) ∧
      (∀ b ∈ (rules l).limits, b.measure.score bs ≤ b.maximum)

private def tryTree :=
  (plan.minimizeGroupedTree test (labels.flatMap fun l => (rules l).groups) paths
    (.ofScore fun _ => 0) (labels.flatMap fun l => (rules l).counts)
    (labels.flatMap fun l => (rules l).limits) accept).map Prod.fst

private theorem tryTree_spec (closed : ClosedPaths paths) (ids : (plan.catalog.map Asset.id).Nodup)
    (unique : paths.Nodup) :
    match plan.tryTree test paths rules labels accept with
    | none => ¬ ∃ parts, plan.MeetsTreeRules test paths rules labels accept parts
    | some parts => plan.Conforms paths parts ∧
        plan.MeetsTreeRules test paths rules labels accept parts := by
  let gs := labels.flatMap fun l => (rules l).groups
  let counts := labels.flatMap fun l => (rules l).counts
  let limits := labels.flatMap fun l => (rules l).limits
  let zero : Assignment.Objective (List S × Asset I D) := .ofScore fun _ => 0
  have spec := plan.minimizeGroupedTree_spec test gs paths zero counts limits accept
  unfold tryTree
  cases h : plan.minimizeGroupedTree test gs paths zero counts limits accept <;> rw [h] at spec
  · rintro ⟨parts,bs,fit,rfl,pass,ok⟩
    refine spec ⟨closed,ids,unique⟩ bs ⟨fit,?_,?_,?_,pass⟩
    · exact List.forall_mem_flatMap.mpr fun l m => (ok l m).2.1
    · exact List.forall_mem_flatMap.mpr fun l m => (ok l m).2.2
    · apply (Hierarchy.acceptsGroups_iff ..).mpr
      exact ⟨(plan.bindings_conform closed ids unique fit).1.1,
        List.forall_mem_flatMap.mpr fun l m =>
          ((Hierarchy.acceptsGroups_iff ..).mp (ok l m).1).2⟩
  · rename_i result
    obtain ⟨parts,total⟩ := result
    obtain ⟨valid,all,pass,⟨bs,⟨fit,ct,lt,_⟩,eq,_⟩,_⟩ := spec
    obtain ⟨clean,groups⟩ := (Hierarchy.acceptsGroups_iff ..).mp all
    refine ⟨valid,bs,fit,eq,pass,fun l m => ⟨?_,?_,?_⟩⟩
    · exact (Hierarchy.acceptsGroups_iff ..).mpr ⟨clean,List.forall_mem_flatMap.mp groups l m⟩
    · exact List.forall_mem_flatMap.mp ct l m
    · exact List.forall_mem_flatMap.mp lt l m

/-- Diagnose a fixed layout. Keep the plan and final predicate fixed while
isolating one failing sublist of labels in input order. -/
def diagnoseTree (accept : Hierarchy I S D → Bool := fun _ => true) : TreeDiagnosis I S D L :=
  match missingPath? paths with
  | some p => .missingPath p
  | none =>
    if (plan.catalog.map Asset.id).Nodup then
      if paths.Nodup then
        match plan.tryTree test paths rules labels accept with
        | some parts => .built parts
        | none =>
          let core := Assignment.isolate
            (fun ls => (plan.tryTree test paths rules ls accept).isSome) labels
          if core.isEmpty then .impossible else .conflict core
      else .duplicatePaths
    else .duplicateIds

theorem diagnoseTree_spec :
    let ready := ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup
    let feasible := fun ls => ∃ parts, plan.MeetsTreeRules test paths rules ls accept parts
    match plan.diagnoseTree test paths rules labels accept with
    | .missingPath p => p ∉ paths ∧ (p = [] ∨ ∃ q ∈ paths, q.dropLast = p)
    | .duplicateIds => ClosedPaths paths ∧ ¬ (plan.catalog.map Asset.id).Nodup
    | .duplicatePaths => ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ ¬ paths.Nodup
    | .built parts => ready ∧ plan.Conforms paths parts ∧
        plan.MeetsTreeRules test paths rules labels accept parts
    | .impossible => ready ∧ ¬ feasible [] ∧ ¬ feasible labels
    | .conflict core => ready ∧ core.Sublist labels ∧ core ≠ [] ∧
        ¬ feasible labels ∧ ¬ feasible core ∧
        ∀ ls, ls.Sublist core → ls.length < core.length → feasible ls := by
  intro ready feasible
  unfold diagnoseTree
  cases layout : missingPath? paths with
  | some p => exact missingPath?_spec layout
  | none =>
    have closed := (missingPath?_eq_none paths).mp layout
    dsimp only
    by_cases ids : (plan.catalog.map Asset.id).Nodup
    case neg => rw [ite_eq_right ids]; exact ⟨closed,ids⟩
    rw [ite_eq_left ids]
    by_cases unique : paths.Nodup
    case neg => rw [ite_eq_right unique]; exact ⟨closed,ids,unique⟩
    rw [ite_eq_left unique]
    have valid : ready := ⟨closed,ids,unique⟩
    have result := plan.tryTree_spec test paths rules labels accept closed ids unique
    cases h : plan.tryTree test paths rules labels accept <;> rw [h] at result
    · let check := fun ls => (plan.tryTree test paths rules ls accept).isSome
      have exactCheck : ∀ ls, check ls ↔ feasible ls := by
        intro ls
        have spec := plan.tryTree_spec test paths rules ls accept closed ids unique
        unfold check
        cases eq : plan.tryTree test paths rules ls accept <;> rw [eq] at spec
        · exact iff_of_false (by simp) spec
        · exact iff_of_true rfl ⟨_,spec.2⟩
      have down : ∀ {xs ys}, ys.Sublist xs → feasible xs → feasible ys := by
        rintro xs ys sub ⟨parts,bs,fit,eq,pass,ok⟩
        exact ⟨parts,bs,fit,eq,pass,fun l m => ok l (sub.subset m)⟩
      obtain ⟨sub,no,smaller⟩ := Assignment.isolate_spec check feasible exactCheck down labels result
      change ¬ feasible (Assignment.isolate check labels) at no
      generalize eq : Assignment.isolate check labels = core at sub no smaller ⊢
      cases core with
      | nil => exact ⟨valid,no,result⟩
      | cons l ls => exact ⟨valid,sub,List.cons_ne_nil _ _,result,no,smaller⟩
    · exact ⟨valid,result⟩

/-- Read each instance path and source asset in the order stored in the hierarchy. -/
def Hierarchy.bindings (parts : Hierarchy I S D) :=
  parts.map fun p => (p.asset.id,p.asset.content)

omit [DecidableEq I] in
theorem Hierarchy.bindings_ofBindings (bs : List (List S × Asset I D)) :
    (Hierarchy.ofBindings paths bs).bindings = bs := by
  unfold Hierarchy.bindings Hierarchy.ofBindings
  rw [List.map_map]
  exact List.map_id bs

/-- Check a label on an assembled tree. Counts and limits use instance order. -/
def TreeRules.accepts (rule : TreeRules I S D R) (parts : Hierarchy I S D) :=
  let bs := parts.bindings
  Hierarchy.acceptsGroups test rule.groups parts &&
    (rule.counts.all fun r => r.accepts bs) &&
    (rule.limits.all fun b => b.measure.score bs ≤ b.maximum)

private theorem satisfies_iff (parts : Hierarchy I S D) :
    Preference.Satisfies (fun l => (rules l).accepts test)
      (plan.MeetsTreeRules test paths rules [] accept) labels parts ↔
      plan.MeetsTreeRules test paths rules labels accept parts := by
  constructor
  · rintro ⟨⟨bs,fit,rfl,pass,_⟩,all⟩
    refine ⟨bs,fit,rfl,pass,fun l m => ?_⟩
    simpa only [TreeRules.accepts,Hierarchy.bindings_ofBindings,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq,and_assoc] using all l m
  · rintro ⟨bs,fit,rfl,pass,all⟩
    refine ⟨⟨bs,fit,rfl,pass,by simp⟩,fun l m => ?_⟩
    simpa only [TreeRules.accepts,Hierarchy.bindings_ofBindings,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq,and_assoc] using all l m

variable (cost : L → Nat) (required prefs : List L)

/-- Keep required labels and minimize the total weight of failed preferences.
Return the assembly, missed labels in input order and the penalty. -/
def repairTree (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (Hierarchy I S D × List L × Nat) :=
  if missingPath? paths = none ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup then
    (Preference.minimize (fun ls => plan.tryTree test paths rules ls accept)
      cost required prefs).map fun (parts,total) =>
        (parts,Preference.missed (fun l => (rules l).accepts test) prefs parts,total)
  else none

theorem repairTree_spec :
    let valid := ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup
    let meets := plan.MeetsTreeRules test paths rules required accept
    let missed := Preference.missed (fun l => (rules l).accepts test) prefs
    match plan.repairTree test paths rules cost required prefs accept with
    | none => valid → ∀ parts, ¬ meets parts
    | some (parts,unmet,total) =>
      plan.Conforms paths parts ∧ meets parts ∧ unmet = missed parts ∧
      total = (unmet.map cost).sum ∧
      ∀ other, meets other → total ≤ ((missed other).map cost).sum := by
  intro valid meets missed
  unfold repairTree
  by_cases ready : missingPath? paths = none ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup
  case neg =>
    rw [ite_eq_right ready]
    rw [missingPath?_eq_none] at ready
    exact fun ok => (ready ok).elim
  rw [ite_eq_left ready]
  rw [missingPath?_eq_none] at ready
  let solve := fun ls => plan.tryTree test paths rules ls accept
  have ok : Preference.SolverSpec solve (fun l => (rules l).accepts test)
      (plan.MeetsTreeRules test paths rules [] accept) := by
    intro ls
    have spec := plan.tryTree_spec test paths rules ls accept ready.1 ready.2.1 ready.2.2
    unfold solve
    cases h : plan.tryTree test paths rules ls accept <;> rw [h] at spec
    · exact fun p hp => spec ⟨p,(plan.satisfies_iff test paths rules ls accept p).mp hp⟩
    · exact (plan.satisfies_iff test paths rules ls accept _).mpr spec.2
  have best := Preference.minimize_spec solve _ cost _ ok required prefs
  cases h : Preference.minimize solve cost required prefs <;> rw [h] at best
  · exact fun _ p hp => best p ((plan.satisfies_iff test paths rules required accept p).mpr hp)
  · rename_i result
    obtain ⟨parts,total⟩ := result
    have hit := (plan.satisfies_iff test paths rules required accept parts).mp best.1
    refine ⟨?_,hit,rfl,best.2.1,fun p hp => best.2.2 p
      ((plan.satisfies_iff test paths rules required accept p).mpr hp)⟩
    obtain ⟨bs,fit,rfl,_⟩ := hit
    exact (plan.bindings_conform ready.1 ready.2.1 ready.2.2 fit).1

end Gamelib.AssetPlan
