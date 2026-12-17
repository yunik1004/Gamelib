import Gamelib.Verification.Assignment.Isolation
import Gamelib.Presentation.Hierarchy.Diagnosis.Rules
import Gamelib.Presentation.Hierarchy.Groups

namespace Gamelib.AssetPlan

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

private def tryTree :=
  (plan.minimizeGroupedTree test (labels.flatMap fun l => (rules l).groups) paths
    (.ofScore fun _ => 0) (labels.flatMap fun l => (rules l).counts)
    (labels.flatMap fun l => (rules l).limits) accept).map Prod.fst

private theorem tryTree_result :
    match plan.tryTree test paths rules labels accept with
    | none => ClosedPaths paths → (plan.catalog.map Asset.id).Nodup → paths.Nodup →
        ¬ ∃ parts, plan.MeetsTreeRules test paths rules labels accept parts
    | some parts => plan.Conforms paths parts ∧
        plan.MeetsTreeRules test paths rules labels accept parts := by
  let gs := labels.flatMap fun l => (rules l).groups
  let counts := labels.flatMap fun l => (rules l).counts
  let limits := labels.flatMap fun l => (rules l).limits
  let zero : Assignment.Objective (List S × Asset I D) := .ofScore fun _ => 0
  have spec := plan.minimizeGroupedTree_spec test gs paths zero counts limits accept
  unfold tryTree
  cases h : plan.minimizeGroupedTree test gs paths zero counts limits accept <;> rw [h] at spec
  · rintro closed ids unique ⟨parts,bs,fit,rfl,pass,ok⟩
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

private theorem tryTree_spec (closed : ClosedPaths paths) (ids : (plan.catalog.map Asset.id).Nodup)
    (unique : paths.Nodup) :
    match plan.tryTree test paths rules labels accept with
    | none => ¬ ∃ parts, plan.MeetsTreeRules test paths rules labels accept parts
    | some parts => plan.Conforms paths parts ∧
        plan.MeetsTreeRules test paths rules labels accept parts := by
  have result := plan.tryTree_result test paths rules labels accept
  cases h : plan.tryTree test paths rules labels accept <;> rw [h] at result
  · exact result closed ids unique
  · exact result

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

variable (cost : L → Nat) (required prefs : List L)

/-- Keep required labels and minimize the total weight of failed preferences.
Return the assembly, missed labels in input order and the penalty. -/
def repairTree (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (Hierarchy I S D × List L × Nat) :=
  if missingPath? paths = none ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup then
    (Preference.minimize (fun ls => plan.tryTree test paths rules ls accept)
      cost required prefs).map fun (parts,total) =>
        (parts,TreeRules.missed test rules prefs parts,total)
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
    · exact fun p hp => spec ⟨p,(plan.satisfies_iff_meetsTreeRules test paths rules ls accept p).mp hp⟩
    · exact (plan.satisfies_iff_meetsTreeRules test paths rules ls accept _).mpr spec.2
  have best := Preference.minimize_spec solve _ cost _ ok required prefs
  cases h : Preference.minimize solve cost required prefs <;> rw [h] at best
  · exact fun _ p hp => best p ((plan.satisfies_iff_meetsTreeRules test paths rules required accept p).mpr hp)
  · rename_i result
    obtain ⟨parts,total⟩ := result
    have hit := (plan.satisfies_iff_meetsTreeRules test paths rules required accept parts).mp best.1
    refine ⟨?_,hit,rfl,best.2.1,fun p hp => best.2.2 p
      ((plan.satisfies_iff_meetsTreeRules test paths rules required accept p).mpr hp)⟩
    obtain ⟨bs,fit,rfl,_⟩ := hit
    exact (plan.bindings_conform ready.1 ready.2.1 ready.2.2 fit).1

/-- One layout and its complete mounted instances. -/
structure TreeExample (I S D : Type) where
  paths : List (List S)
  parts : Hierarchy I S D

variable (layouts : List (List (List S)))

/-- Search layouts in order and stop at the first feasible assembly.
Use `auditTreeRule` to report malformed layouts and duplicate catalog IDs separately. -/
def findTree? (layouts : List (List (List S)))
    (accept : Hierarchy I S D → Bool := fun _ => true) : Option (TreeExample I S D) :=
  layouts.findSome? fun ps =>
    (plan.tryTree test ps rules labels accept).map (TreeExample.mk ps)

/-- A witness must satisfy the catalog, groups, counts, budgets and admission
predicate in one of the supplied layouts. -/
def AdmittedTree (layouts : List (List (List S))) (x : TreeExample I S D) :=
  x.paths ∈ layouts ∧ plan.Conforms x.paths x.parts ∧
    plan.MeetsTreeRules test x.paths rules labels accept x.parts

private theorem noAdmittedTree (miss : ∀ ps ∈ layouts,
    (plan.tryTree test ps rules labels accept).map (TreeExample.mk ps) = none) :
    ∀ x, ¬ plan.AdmittedTree test rules labels accept layouts x := by
  rintro x ⟨mem,valid,meets⟩
  have result := plan.tryTree_result test x.paths rules labels accept
  rw [Option.map_eq_none_iff.mp (miss x.paths mem)] at result
  exact result valid.2.2.2.1 valid.2.1 valid.2.2.1 ⟨_,meets⟩

/-- A successful search skips only layouts with no admitted tree. A failed search
rules out every admitted tree, even if some layouts are malformed. -/
theorem findTree?_spec (layouts : List (List (List S)))
    (accept : Hierarchy I S D → Bool := fun _ => true) :
    match plan.findTree? test rules labels layouts accept with
    | none => ∀ x, ¬ plan.AdmittedTree test rules labels accept layouts x
    | some x => plan.AdmittedTree test rules labels accept layouts x ∧
        ∃ pre post, layouts = pre ++ x.paths :: post ∧
          ∀ y, ¬ plan.AdmittedTree test rules labels accept pre y := by
  unfold findTree?
  split
  next h =>
    exact plan.noAdmittedTree test rules labels accept layouts
      (List.findSome?_eq_none_iff.mp h)
  next x h =>
    obtain ⟨pre,ps,post,eq,hit,prior⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have result := plan.tryTree_result test ps rules labels accept
    rw [found] at result
    exact ⟨⟨by simp [eq],result⟩,pre,post,eq,
      plan.noAdmittedTree test rules labels accept pre prior⟩

/-- On valid inputs, failure rules out even a binding satisfying the selected rules. -/
theorem findTree?_of_valid (layouts : List (List (List S))) (accept : Hierarchy I S D → Bool)
    (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) :
    match plan.findTree? test rules labels layouts accept with
    | none => ∀ ps ∈ layouts, ¬ ∃ p, plan.MeetsTreeRules test ps rules labels accept p
    | some x => plan.AdmittedTree test rules labels accept layouts x := by
  have result := plan.findTree?_spec test rules labels layouts accept
  split <;> rename_i h <;> rw [h] at result
  · rintro ps mem ⟨p,meets⟩
    apply result ⟨ps,p⟩
    refine ⟨mem,?_,meets⟩
    obtain ⟨bs,fit,rfl,_⟩ := meets
    exact (plan.bindings_conform (valid ps mem).1 ids (valid ps mem).2 fit).1
  · exact result.1

theorem AdmittedTree.weaken {xs ys : List L} (sub : ys.Sublist xs) {y}
    (ok : plan.AdmittedTree test rules xs accept layouts y) :
    plan.AdmittedTree test rules ys accept layouts y := by
  obtain ⟨mem,clean,bs,fit,eq,pass,all⟩ := ok
  exact ⟨mem,clean,bs,fit,eq,pass,fun l m => all l (sub.subset m)⟩

section Examples
variable {K : Type} (protect : K → Hierarchy I S D → Bool) (cases : List K)

/-- Find one assembly per case, preserving input order and repetitions.
Outer none rejects malformed inputs. An absent witness rules out just that case. -/
def treeCaseExamples (layouts : List (List (List S))) (protect : K → Hierarchy I S D → Bool)
    (cases : List K) (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (List (K × Option (TreeExample I S D))) :=
  if (plan.catalog.map Asset.id).Nodup ∧ layouts.all validLayout then
    some (cases.map fun k => (k,plan.findTree? test rules labels layouts (fun p => accept p && protect k p)))
  else none

/-- Every witness satisfies its case under the supplied labels. A missing
witness excludes all admitted assemblies across all supplied layouts. -/
theorem treeCaseExamples_spec :
    let valid := (plan.catalog.map Asset.id).Nodup ∧
      ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup
    let eligible := plan.AdmittedTree test rules labels accept layouts
    match plan.treeCaseExamples test rules labels layouts protect cases accept with
    | none => ¬valid
    | some rows => valid ∧ rows.map Prod.fst = cases ∧
      ∀ k result, (k,result) ∈ rows →
        match result with
        | none => ∀ x, eligible x → ¬protect k x.parts
        | some x => eligible x ∧ protect k x.parts := by
  intro valid eligible
  unfold treeCaseExamples
  by_cases h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all validLayout
  · rw [ite_eq_left h]
    have ready : valid := by simpa only [List.all_eq_true,validLayout_iff] using h
    refine ⟨ready,by simp [Function.comp_def],?_⟩
    intro k result mem
    obtain ⟨key,_,eq⟩ := List.mem_map.mp mem
    cases eq
    let passes := fun p => accept p && protect k p
    have spec := plan.findTree?_of_valid test rules labels layouts passes ready.1 ready.2
    cases found : plan.findTree? test rules labels layouts (fun p => accept p && protect k p) with
    | none =>
      rw [found] at spec
      rintro x ⟨inside,_,bs,fit,eq,ok,all⟩ pass
      exact spec _ inside ⟨_,bs,fit,eq,by simp [passes,ok,pass],all⟩
    | some x =>
      rw [found] at spec
      obtain ⟨inside,clean,bs,fit,eq,both,all⟩ := spec
      simp [passes] at both
      obtain ⟨ok,pass⟩ := both
      exact ⟨⟨inside,clean,bs,fit,eq,ok,all⟩,pass⟩
  · rw [ite_eq_right h]
    simpa only [List.all_eq_true,validLayout_iff] using h

end Examples

end Gamelib.AssetPlan
