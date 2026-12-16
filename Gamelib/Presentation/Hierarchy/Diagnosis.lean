import Gamelib.Core.SublistCost
import Gamelib.Presentation.Hierarchy.Groups
import Gamelib.Verification.Assignment.Optimization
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

/-- One layout and its complete mounted instances. -/
structure TreeExample (I S D : Type) where
  paths : List (List S)
  parts : Hierarchy I S D

/-- Outcomes for a rule checked across alternative layouts. -/
inductive TreeAudit (I S D : Type) where
  | duplicateIds
  | invalidLayout (paths : List (List S))
  | infeasible
  | always (pass : TreeExample I S D)
  | never (fail : TreeExample I S D)
  | mixed (pass fail : TreeExample I S D)

variable (layouts : List (List (List S)))

private def goodLayout (ps : List (List S)) : Bool :=
  (missingPath? ps).isNone && ps.Nodup

private theorem goodLayout_iff (ps : List (List S)) :
    goodLayout ps ↔ ClosedPaths ps ∧ ps.Nodup := by
  simp [goodLayout,missingPath?_eq_none]

private def findTree (layouts : List (List (List S))) :=
  layouts.findSome? fun ps =>
    (plan.tryTree test ps rules labels accept).map (TreeExample.mk ps)

/-- A witness must satisfy the catalog, groups, counts, budgets and admission
predicate in one of the supplied layouts. -/
def AdmittedTree (layouts : List (List (List S))) (x : TreeExample I S D) :=
  x.paths ∈ layouts ∧ plan.Conforms x.paths x.parts ∧
    plan.MeetsTreeRules test x.paths rules labels accept x.parts

private theorem findTree_spec (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) :
    match plan.findTree test rules labels accept layouts with
    | none => ∀ ps ∈ layouts, ¬ ∃ p, plan.MeetsTreeRules test ps rules labels accept p
    | some x => plan.AdmittedTree test rules labels accept layouts x := by
  unfold findTree
  split
  next h =>
    intro ps mem
    have miss := List.findSome?_eq_none_iff.mp h ps mem
    simp only [Option.map_eq_none_iff] at miss
    have spec := plan.tryTree_spec test ps rules labels accept (valid ps mem).1 ids (valid ps mem).2
    rw [miss] at spec
    exact spec
  next x h =>
    obtain ⟨pre,ps,post,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
    have mem : ps ∈ layouts := by simp [eq]
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have spec := plan.tryTree_spec test ps rules labels accept (valid ps mem).1 ids (valid ps mem).2
    rw [found] at spec
    exact ⟨mem,spec⟩

/-- Search all layouts for a witness and then for an opposite verdict.
Validate catalog IDs and all layouts before searching. -/
def auditTreeRule (layouts : List (List (List S))) (check : Hierarchy I S D → Bool)
    (accept : Hierarchy I S D → Bool := fun _ => true) : TreeAudit I S D :=
  if (plan.catalog.map Asset.id).Nodup then
    match layouts.find? (fun ps => !goodLayout ps) with
    | some ps => .invalidLayout ps
    | none =>
      match plan.findTree test rules labels accept layouts with
      | none => .infeasible
      | some x =>
        let verdict := check x.parts
        match plan.findTree test rules labels (fun p => accept p && check p != verdict) layouts with
        | none => if verdict then .always x else .never x
        | some y => if verdict then .mixed x y else .mixed y x
  else .duplicateIds

theorem auditTreeRule_spec (check : Hierarchy I S D → Bool) :
    let eligible := plan.AdmittedTree test rules labels accept layouts
    match plan.auditTreeRule test rules labels layouts check accept with
    | .duplicateIds => ¬(plan.catalog.map Asset.id).Nodup
    | .invalidLayout ps => ps ∈ layouts ∧ ¬(ClosedPaths ps ∧ ps.Nodup)
    | .infeasible => ∀ ps ∈ layouts, ¬ ∃ p, plan.MeetsTreeRules test ps rules labels accept p
    | .always x => eligible x ∧ ∀ y, eligible y → check y.parts = true
    | .never x => eligible x ∧ ∀ y, eligible y → check y.parts = false
    | .mixed x y => eligible x ∧ check x.parts = true ∧ eligible y ∧ check y.parts = false := by
  unfold auditTreeRule
  by_cases ids : (plan.catalog.map Asset.id).Nodup
  · simp only [ids,↓reduceIte]
    cases bad : layouts.find? (fun ps => !goodLayout ps) with
    | some ps =>
      refine ⟨List.mem_of_find?_eq_some bad,?_⟩
      simpa [← goodLayout_iff] using List.find?_some bad
    | none =>
      have valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup := by
        simpa [← goodLayout_iff] using List.find?_eq_none.mp bad
      have first := plan.findTree_spec test rules labels accept layouts ids valid
      cases h : plan.findTree test rules labels accept layouts with
      | none => rw [h] at first; exact first
      | some x =>
        rw [h] at first
        let opposite := fun p => accept p && check p != check x.parts
        have second := plan.findTree_spec test rules labels opposite layouts ids valid
        dsimp only
        cases other : plan.findTree test rules labels opposite layouts with
        | none =>
          rw [other] at second
          have same (y) (ok : plan.AdmittedTree test rules labels accept layouts y) :
              check y.parts = check x.parts := by
            obtain ⟨mem,_,bs,fit,eq,pass,all⟩ := ok
            apply Classical.byContradiction
            intro diff
            exact second _ mem ⟨y.parts,bs,fit,eq,by simp [opposite,pass,diff],all⟩
          cases verdict : check x.parts <;> simp [first] <;>
            exact fun y ok => (same y ok).trans verdict
        | some y =>
          rw [other] at second
          obtain ⟨mem,clean,bs,fit,eq,both,all⟩ := second
          simp [opposite] at both
          have ok : plan.AdmittedTree test rules labels accept layouts y :=
            ⟨mem,clean,bs,fit,eq,both.1,all⟩
          cases verdict : check x.parts <;> simp [first,ok,verdict] <;> grind
  · simp [ids]

/-- A Boolean verdict requires at least one example and no counterexample. -/
def TreeAudit.verdict : TreeAudit I S D → Option Bool
  | .always _ => some true
  | .never _ => some false
  | _ => none

/-- Keep a sufficient sublist of labels for a uniform verdict. Removing any
further label admits an opposite example. The catalog, layouts and admission
predicate stay fixed. Different orders can yield different sufficient sets. -/
def explainTreeRule (layouts : List (List (List S))) (check : Hierarchy I S D → Bool)
    (accept : Hierarchy I S D → Bool := fun _ => true) : Option (Bool × List L) :=
  (plan.auditTreeRule test rules labels layouts check accept).verdict.map fun verdict =>
    let opposite := fun p => accept p && check p != verdict
    let fails := fun ls => (plan.findTree test rules ls opposite layouts).isSome
    (verdict,Assignment.isolate fails labels)

theorem explainTreeRule_verdict (check : Hierarchy I S D → Bool) :
    (plan.explainTreeRule test rules labels layouts check accept).map Prod.fst =
      (plan.auditTreeRule test rules labels layouts check accept).verdict := by
  simp [explainTreeRule,Function.comp_def]

private theorem verdict_spec (check : Hierarchy I S D → Bool) {v : Bool}
    (h : (plan.auditTreeRule test rules labels layouts check accept).verdict = some v) :
    (plan.catalog.map Asset.id).Nodup ∧ (∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) ∧
    (∃ x, plan.AdmittedTree test rules labels accept layouts x) ∧
    ∀ y, plan.AdmittedTree test rules labels accept layouts y → check y.parts = v := by
  have ready : (plan.catalog.map Asset.id).Nodup ∧
      ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup := by
    unfold auditTreeRule at h
    split at h
    · rename_i ids
      split at h
      · contradiction
      · rename_i good
        exact ⟨ids,by simpa [← goodLayout_iff] using List.find?_eq_none.mp good⟩
    · contradiction
  refine ⟨ready.1,ready.2,?_⟩
  have spec := plan.auditTreeRule_spec test rules labels accept layouts check
  cases out : plan.auditTreeRule test rules labels layouts check accept <;>
    rw [out] at h spec <;> simp only [TreeAudit.verdict,Option.some.injEq] at h <;>
    try contradiction
  all_goals subst v; exact ⟨⟨_,spec.1⟩,spec.2⟩

private theorem counterexample_iff (check : Hierarchy I S D → Bool) (b : Bool)
    (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) (ls : List L) :
    (plan.findTree test rules ls (fun p => accept p && check p != b) layouts).isSome ↔
      ∃ y, plan.AdmittedTree test rules ls accept layouts y ∧ check y.parts ≠ b := by
  let opposite := fun p => accept p && check p != b
  have spec := plan.findTree_spec test rules ls opposite layouts ids valid
  change (plan.findTree test rules ls opposite layouts).isSome ↔ _
  cases h : plan.findTree test rules ls opposite layouts with
  | none =>
    rw [h] at spec
    apply iff_of_false (by simp)
    rintro ⟨y,⟨mem,_,bs,fit,eq,pass,ok⟩,diff⟩
    exact spec _ mem ⟨_,bs,fit,eq,by simp [opposite,pass,diff],ok⟩
  | some y =>
    rw [h] at spec
    obtain ⟨mem,clean,bs,fit,eq,both,all⟩ := spec
    simp [opposite] at both
    exact iff_of_true rfl ⟨y,⟨mem,clean,bs,fit,eq,both.1,all⟩,both.2⟩

theorem AdmittedTree.weaken {xs ys : List L} (sub : ys.Sublist xs) {y}
    (ok : plan.AdmittedTree test rules xs accept layouts y) :
    plan.AdmittedTree test rules ys accept layouts y := by
  obtain ⟨mem,clean,bs,fit,eq,pass,all⟩ := ok
  exact ⟨mem,clean,bs,fit,eq,pass,fun l m => all l (sub.subset m)⟩

/-- The explanation still admits an original witness. Every assembly admitted
by the explanation has the verdict, and every proper sublist admits a counterexample. -/
theorem explainTreeRule_spec (check : Hierarchy I S D → Bool) {v : Bool} {core : List L}
    (hit : plan.explainTreeRule test rules labels layouts check accept = some (v,core)) :
    let eligible := fun ls => plan.AdmittedTree test rules ls accept layouts
    core.Sublist labels ∧ (∃ x, eligible labels x ∧ eligible core x) ∧
      (∀ y, eligible core y → check y.parts = v) ∧
      ∀ ls, ls.Sublist core → ls.length < core.length →
        ∃ y, eligible ls y ∧ check y.parts ≠ v := by
  intro eligible
  unfold explainTreeRule at hit
  obtain ⟨b,verdict,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨ids,valid,⟨x,xok⟩,uniform⟩ :=
    plan.verdict_spec test rules labels accept layouts check verdict
  let opposite := fun p => accept p && check p != b
  let fails := fun ls => (plan.findTree test rules ls opposite layouts).isSome
  let counter := fun ls => ∃ y, eligible ls y ∧ check y.parts ≠ b
  have exactCheck := plan.counterexample_iff test rules accept layouts check b ids valid
  have weaken {xs ys : List L} (sub : ys.Sublist xs) {y} (ok : eligible xs y) : eligible ys y :=
    AdmittedTree.weaken plan test rules accept layouts sub ok
  have down : ∀ {xs ys}, ys.Sublist xs → counter xs → counter ys := by
    rintro xs ys sub ⟨y,ok,diff⟩
    exact ⟨y,weaken sub ok,diff⟩
  have no : ¬ counter labels := fun ⟨y,ok,diff⟩ => diff (uniform y ok)
  obtain ⟨sub,none,smaller⟩ := Assignment.isolate_spec fails counter exactCheck down labels no
  exact ⟨sub,⟨x,xok,weaken sub xok⟩,fun y ok =>
    Classical.byContradiction fun diff => none ⟨y,ok,diff⟩,smaller⟩

private def labelPrice (cost : L → Nat) (width : Nat) (l : L) :=
  cost l * (width+1) + 1

private theorem price_sum (width : Nat) (ls : List L) :
    (ls.map (labelPrice cost width)).sum = (ls.map cost).sum * (width+1) + ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,labelPrice,Nat.add_mul]
    omega

private theorem price_best {xs ys : List L} (sub : ys.Sublist labels)
    (best : (xs.map (labelPrice cost labels.length)).sum ≤
      (ys.map (labelPrice cost labels.length)).sum) :
    (xs.map cost).sum ≤ (ys.map cost).sum ∧
    ((xs.map cost).sum = (ys.map cost).sum → xs.length ≤ ys.length) := by
  rw [price_sum,price_sum] at best
  constructor
  · apply Nat.le_of_not_lt
    intro lt
    have gap := Nat.mul_le_mul_right (labels.length+1) lt
    rw [Nat.succ_mul] at gap
    have := sub.length_le
    omega
  · intro same
    rw [same] at best
    omega

private def sufficient (check : Hierarchy I S D → Bool) (v : Bool) (ls : List L) :=
  !(plan.findTree test rules ls (fun p => accept p && check p != v) layouts).isSome

private theorem sufficient_iff (check : Hierarchy I S D → Bool) (v : Bool)
    (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) (ls : List L) :
    plan.sufficient test rules accept layouts check v ls ↔
      ∀ y, plan.AdmittedTree test rules ls accept layouts y → check y.parts = v := by
  unfold sufficient
  rw [Bool.not_eq_true', Bool.eq_false_iff,ne_eq,
    plan.counterexample_iff test rules accept layouts check v ids valid]
  simp

private theorem sufficient_up (check : Hierarchy I S D → Bool) (v : Bool)
    (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) :
    ∀ xs ys, xs.Sublist ys → plan.sufficient test rules accept layouts check v xs →
      plan.sufficient test rules accept layouts check v ys := by
  intro xs ys sub
  simp only [plan.sufficient_iff test rules accept layouts check v ids valid]
  exact fun forces y ok => forces y (AdmittedTree.weaken plan test rules accept layouts sub ok)

/-- Minimize total label cost, then label count. Zero cost for every label
selects a shortest explanation. A nonuniform audit returns none. -/
def minimumTreeExplanation (layouts : List (List (List S))) (check : Hierarchy I S D → Bool)
    (cost : L → Nat := fun _ => 0) (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (Bool × List L) :=
  match h : (plan.auditTreeRule test rules labels layouts check accept).verdict with
  | none => none
  | some v =>
    let ready := plan.verdict_spec test rules labels accept layouts check h
    let price := labelPrice cost labels.length
    let result := SublistCost.cheapestUpward? price labels
      (plan.sufficient test rules accept layouts check v) (labels.map price).sum
      (plan.sufficient_up test rules accept layouts check v ready.1 ready.2.1)
    some (v,result.getD labels)

/-- The optimal explanation exists exactly for uniform, nonempty audits. -/
theorem minimumTreeExplanation_verdict (check : Hierarchy I S D → Bool) :
    (plan.minimumTreeExplanation test rules labels layouts check cost accept).map Prod.fst =
      (plan.auditTreeRule test rules labels layouts check accept).verdict := by
  unfold minimumTreeExplanation
  split <;> rename_i h <;> exact h.symm

/-- Compare with every sufficient sublist, including those outside the
explanation returned by deletion. The original witness survives. -/
theorem minimumTreeExplanation_spec (check : Hierarchy I S D → Bool) {v : Bool} {core : List L}
    (hit : plan.minimumTreeExplanation test rules labels layouts check cost accept = some (v,core)) :
    let eligible := fun ls => plan.AdmittedTree test rules ls accept layouts
    let forces := fun ls => ∀ y, eligible ls y → check y.parts = v
    core.Sublist labels ∧ (∃ x, eligible labels x ∧ eligible core x) ∧ forces core ∧
      ∀ other, other.Sublist labels → forces other →
        (core.map cost).sum ≤ (other.map cost).sum ∧
        ((core.map cost).sum = (other.map cost).sum → core.length ≤ other.length) := by
  intro eligible forces
  unfold minimumTreeExplanation at hit
  split at hit
  · contradiction
  next b verdict =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    obtain ⟨ids,valid,⟨x,ok⟩,uniform⟩ :=
      plan.verdict_spec test rules labels accept layouts check verdict
    let price := labelPrice cost labels.length
    let enough := plan.sufficient test rules accept layouts check b
    have exactCheck := plan.sufficient_iff test rules accept layouts check b ids valid
    have best := SublistCost.cheapest_spec price labels enough (labels.map price).sum
    simp only [SublistCost.cheapestUpward_eq]
    cases found : SublistCost.cheapest? price labels enough (labels.map price).sum with
    | none =>
      rw [found] at best
      exact absurd (best labels (List.Sublist.refl _) ((exactCheck labels).mpr uniform))
        (Nat.lt_irrefl _)
    | some ls =>
      rw [found] at best
      obtain ⟨sub,yes,_,opt⟩ := best
      exact ⟨sub,⟨x,ok,AdmittedTree.weaken plan test rules accept layouts sub ok⟩,
        (exactCheck ls).mp yes,fun ys ysSub pass =>
          price_best labels cost ysSub (opt ys ysSub ((exactCheck ys).mpr pass))⟩

/-- Witnesses for both directions of a change to the active labels. Each
witness lists every rejecting label on the opposite side in input order. -/
structure TreeRuleChange (I S D L : Type) where
  lost : Option (TreeExample I S D × List L)
  gained : Option (TreeExample I S D × List L)

section Comparison
variable [DecidableEq L] (old new : List L)

private def coversLayout (ps : List (List S)) : Bool :=
  let counts := old.flatMap fun l => (rules l).counts
  let rows := ps.map plan.choices
  new.all fun l => l ∈ old ||
    ((rules l).groups.isEmpty && (rules l).limits.isEmpty &&
      (rules l).counts.all fun r => r.impliedBy rows counts)

private theorem covered_layout {x : TreeExample I S D}
    (covered : plan.coversLayout rules old new x.paths)
    (ok : plan.AdmittedTree test rules old accept layouts x) :
    plan.AdmittedTree test rules new accept layouts x := by
  obtain ⟨mem,clean,bs,fit,eq,pass,all⟩ := ok
  refine ⟨mem,clean,bs,fit,eq,pass,fun l m => ?_⟩
  have cert := List.all_eq_true.mp covered l m
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,List.isEmpty_iff] at cert
  rcases cert with kept | ⟨⟨groups,limits⟩,counts⟩
  · exact all _ kept
  refine ⟨(Hierarchy.acceptsGroups_iff ..).mpr ⟨clean.1,by simp [groups]⟩,?_,by simp [limits]⟩
  intro r mr
  exact r.accepts_of_impliedBy (List.all_eq_true.mp counts r mr)
    ((plan.fits_iff _ _).mpr fit).1 (List.forall_mem_flatMap.mpr fun k mk => (all k mk).2.1)

private def uncheckedLayouts :=
  layouts.filter fun ps => !plan.coversLayout rules old new ps

private def differenceWitness (old new : List L) :=
  if new ⊆ old then none else
  let holds := fun l => (rules l).accepts test
  (plan.findTree test rules old
    (fun p => accept p && !(new.all fun l => holds l p)) (plan.uncheckedLayouts rules layouts old new)).map fun x =>
      (x,Preference.missed holds new x.parts)

/-- A missing witness proves inclusion, including when the source admits
nothing. A witness identifies an assembly excluded by the other label list. -/
def TreeDifference (result : Option (TreeExample I S D × List L)) : Prop :=
  let source := plan.AdmittedTree test rules old accept layouts
  let target := plan.AdmittedTree test rules new accept layouts
  match result with
  | none => ∀ x, source x → target x
  | some (x,failed) => source x ∧ ¬target x ∧ failed ≠ [] ∧
      failed = new.filter fun l => !(rules l).accepts test x.parts

private theorem differenceWitness_spec (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) :
    plan.TreeDifference test rules accept layouts old new
      (plan.differenceWitness test rules accept layouts old new) := by
  let holds := fun l => (rules l).accepts test
  let passes := fun p => accept p && !(new.all fun l => holds l p)
  let pending := plan.uncheckedLayouts rules layouts old new
  have spec := plan.findTree_spec test rules old passes pending ids
    (fun ps mem => valid ps (List.mem_filter.mp mem).1)
  unfold differenceWitness
  by_cases included : new ⊆ old
  · rw [ite_eq_left included]
    rintro x ⟨mem,clean,bs,fit,eq,pass,all⟩
    exact ⟨mem,clean,bs,fit,eq,pass,fun l m => all l (included m)⟩
  rw [ite_eq_right included]
  change plan.TreeDifference test rules accept layouts old new
    ((plan.findTree test rules old passes pending).map _)
  cases found : plan.findTree test rules old passes pending with
  | none =>
    rw [found] at spec
    intro x hx
    by_cases covered : plan.coversLayout rules old new x.paths
    · exact plan.covered_layout test rules accept layouts old new covered hx
    obtain ⟨mem,clean,ok⟩ := hx
    refine ⟨mem,clean,(plan.satisfies_iff test x.paths rules new accept x.parts).mp
      ⟨((plan.satisfies_iff test x.paths rules old accept x.parts).mpr ok).1,?_⟩⟩
    intro l m
    apply Classical.byContradiction
    intro bad
    have fail : ¬(new.all fun r => holds r x.parts) :=
      fun all => bad (List.all_eq_true.mp all l m)
    obtain ⟨bs,fit,eq,pass,all⟩ := ok
    exact spec _ (List.mem_filter.mpr ⟨mem,by simp [covered]⟩)
      ⟨_,bs,fit,eq,by simp [passes,pass,fail],all⟩
  | some x =>
    rw [found] at spec
    obtain ⟨mem,clean,bs,fit,eq,both,all⟩ := spec
    have pass : accept x.parts := (Bool.and_eq_true_iff.mp both).1
    have fail : ¬(new.all fun l => holds l x.parts) := by
      intro yes
      simp [passes,yes] at both
    refine ⟨⟨(List.mem_filter.mp mem).1,clean,bs,fit,eq,pass,all⟩,?_,?_,rfl⟩
    · intro hit
      exact fail (List.all_eq_true.mpr
        ((plan.satisfies_iff test x.paths rules new accept x.parts).mpr hit.2.2).2)
    · intro empty
      apply fail
      change new.filter (fun l => !holds l x.parts) = [] at empty
      simpa [List.filter_eq_nil_iff,List.all_eq_true] using empty

/-- Compare the complete sets of admitted assemblies under two label lists.
The catalog, layouts and admission check stay fixed. Invalid inputs return none. -/
def compareTreeRules (old new : List L) (layouts : List (List (List S)))
    (accept : Hierarchy I S D → Bool := fun _ => true) : Option (TreeRuleChange I S D L) :=
  if (plan.catalog.map Asset.id).Nodup ∧ layouts.all goodLayout then
    some ⟨plan.differenceWitness test rules accept layouts old new,
      plan.differenceWitness test rules accept layouts new old⟩
  else none

theorem compareTreeRules_spec :
    let valid := (plan.catalog.map Asset.id).Nodup ∧
      ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup
    match plan.compareTreeRules test rules old new layouts accept with
    | none => ¬valid
    | some change => valid ∧
        plan.TreeDifference test rules accept layouts old new change.lost ∧
        plan.TreeDifference test rules accept layouts new old change.gained := by
  intro valid
  unfold compareTreeRules
  by_cases h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all goodLayout
  · rw [ite_eq_left h]
    have ready : valid := by simpa only [List.all_eq_true,goodLayout_iff] using h
    exact ⟨ready,plan.differenceWitness_spec test rules accept layouts old new ready.1 ready.2,
      plan.differenceWitness_spec test rules accept layouts new old ready.1 ready.2⟩
  · rw [ite_eq_right h]
    simpa only [List.all_eq_true,goodLayout_iff] using h

end Comparison

section Examples
variable {K : Type} (protect : K → Hierarchy I S D → Bool) (cases : List K)

/-- Find one assembly per case, preserving input order and repetitions.
Outer none rejects malformed inputs. An absent witness rules out just that case. -/
def treeCaseExamples (layouts : List (List (List S))) (protect : K → Hierarchy I S D → Bool)
    (cases : List K) (accept : Hierarchy I S D → Bool := fun _ => true) :
    Option (List (K × Option (TreeExample I S D))) :=
  if (plan.catalog.map Asset.id).Nodup ∧ layouts.all goodLayout then
    some (cases.map fun k => (k,plan.findTree test rules labels
      (fun p => accept p && protect k p) layouts))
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
  by_cases h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all goodLayout
  · rw [ite_eq_left h]
    have ready : valid := by simpa only [List.all_eq_true,goodLayout_iff] using h
    refine ⟨ready,by simp [Function.comp_def],?_⟩
    intro k result mem
    obtain ⟨key,_,eq⟩ := List.mem_map.mp mem
    cases eq
    let passes := fun p => accept p && protect k p
    have spec := plan.findTree_spec test rules labels passes layouts ready.1 ready.2
    cases found : plan.findTree test rules labels (fun p => accept p && protect k p) layouts with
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
    simpa only [List.all_eq_true,goodLayout_iff] using h

end Examples

section Requirements
variable (check : Hierarchy I S D → Bool) (keep : List (Hierarchy I S D → Bool))

/-- All admitted instances must pass. At least one instance must remain,
and each protected case needs a witness, possibly a different one. -/
def EnforcesTreeRule (ls : List L) : Prop :=
  let eligible := plan.AdmittedTree test rules ls accept layouts
  (∀ y, eligible y → check y.parts) ∧ (∃ y, eligible y) ∧
    ∀ k ∈ keep, ∃ y, eligible y ∧ k y.parts

private def retains (ls : List L) :=
  -- Any protected witness also establishes that the selection is nonempty.
  (if keep.isEmpty then [fun _ => true] else keep).all fun k =>
    (plan.findTree test rules ls (fun p => accept p && k p != false) layouts).isSome

private theorem retains_iff (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) (ls : List L) :
    plan.retains test rules accept layouts keep ls ↔
      (∃ y, plan.AdmittedTree test rules ls accept layouts y) ∧
      ∀ k ∈ keep, ∃ y, plan.AdmittedTree test rules ls accept layouts y ∧ k y.parts := by
  unfold retains
  rw [List.all_eq_true]
  simp only [plan.counterexample_iff test rules accept layouts _ false ids valid ls]
  cases keep with
  | nil => simp
  | cons k ks =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,Bool.not_eq_false]
    refine ⟨fun all => ⟨?_,all⟩,And.right⟩
    obtain ⟨y,ok,_⟩ := all k (List.mem_cons_self ..)
    exact ⟨y,ok⟩

private theorem retains_down (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) {xs ys : List L}
    (sub : xs.Sublist ys) (ok : plan.retains test rules accept layouts keep ys) :
    plan.retains test rules accept layouts keep xs := by
  rw [plan.retains_iff test rules accept layouts keep ids valid] at ok ⊢
  obtain ⟨⟨x,hx⟩,all⟩ := ok
  refine ⟨⟨x,AdmittedTree.weaken plan test rules accept layouts sub hx⟩,fun k mem => ?_⟩
  obtain ⟨y,hy,pass⟩ := all k mem
  exact ⟨y,AdmittedTree.weaken plan test rules accept layouts sub hy,pass⟩

/-- Add a minimum-cost sublist of candidates to the fixed labels. Ties favor
fewer additions. Return none on malformed inputs or when no solution exists. -/
def enforceTreeRule (required candidates : List L) (layouts : List (List (List S)))
    (check : Hierarchy I S D → Bool) (cost : L → Nat := fun _ => 0)
    (accept : Hierarchy I S D → Bool := fun _ => true)
    (keep : List (Hierarchy I S D → Bool) := []) : Option (List L) :=
  if h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all goodLayout then
    have valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup :=
      fun ps mem => (goodLayout_iff ps).mp (List.all_eq_true.mp h.2 ps mem)
    let price := labelPrice cost candidates.length
    SublistCost.cheapestBetween? price candidates
      (fun ls => plan.sufficient test rules accept layouts check true (required ++ ls))
      (fun ls => plan.retains test rules accept layouts keep (required ++ ls))
      (candidates.map price).sum
      (fun _ _ sub => plan.sufficient_up test rules accept layouts check true h.1 valid _ _
        (sub.append_left required))
      (fun _ _ sub => plan.retains_down test rules accept layouts keep h.1 valid
        (sub.append_left required))
  else none

private theorem price_bound {xs ys : List L} (sub : xs.Sublist ys) :
    (xs.map cost).sum ≤ (ys.map cost).sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

/-- Compare the chosen additions with every candidate sublist that enforces
the target and keeps all protected cases feasible. -/
theorem enforceTreeRule_spec (candidates : List L) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧
      ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup
    let works := fun ls =>
      plan.EnforcesTreeRule test rules accept layouts check keep (required ++ ls)
    match plan.enforceTreeRule test rules required candidates layouts check cost accept keep with
    | none => valid → ∀ ls, ls.Sublist candidates → ¬works ls
    | some ls => valid ∧ ls.Sublist candidates ∧ works ls ∧
        ∀ ys, ys.Sublist candidates → works ys →
          (ls.map cost).sum ≤ (ys.map cost).sum ∧
          ((ls.map cost).sum = (ys.map cost).sum → ls.length ≤ ys.length) := by
  intro valid works
  unfold enforceTreeRule
  by_cases h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all goodLayout
  · rw [dite_eq_left h]
    have ready : valid := by simpa only [List.all_eq_true,goodLayout_iff] using h
    let price := labelPrice cost candidates.length
    let ok := fun ls => plan.sufficient test rules accept layouts check true (required ++ ls) &&
      plan.retains test rules accept layouts keep (required ++ ls)
    have iffOk (ls) : ok ls ↔ works ls := by
      unfold ok
      rw [Bool.and_eq_true,plan.sufficient_iff test rules accept layouts check true h.1 ready.2,
        plan.retains_iff test rules accept layouts keep h.1 ready.2]
      rfl
    simp only [SublistCost.cheapestBetween_eq]
    have best := SublistCost.cheapest_spec price candidates ok (candidates.map price).sum
    cases found : SublistCost.cheapest? price candidates ok (candidates.map price).sum with
    | none =>
      rw [found] at best
      exact fun _ ls sub pass => Nat.not_lt_of_le (price_bound price sub)
        (best ls sub ((iffOk ls).mpr pass))
    | some ls =>
      rw [found] at best
      obtain ⟨sub,pass,_,opt⟩ := best
      exact ⟨ready,sub,(iffOk ls).mp pass,fun ys ysSub good =>
        price_best candidates cost ysSub (opt ys ysSub ((iffOk ys).mpr good))⟩
  · rw [dite_eq_right h]
    intro ready
    exact (h ⟨ready.1,List.all_eq_true.mpr fun ps mem =>
      (goodLayout_iff ps).mpr (ready.2 ps mem)⟩).elim

end Requirements
/-- Diagnose enforcement separately from ordinary assembly feasibility.
Protected cases carry caller-defined labels so a conflict can name them. -/
inductive EnforcementDiagnosis (I S D L K : Type) where
  | duplicateIds
  | invalidLayout (paths : List (List S))
  | infeasible
  | noPassing (exampleTree : TreeExample I S D)
  | insufficient (passing : TreeExample I S D)
  | conflict (cases : List K)
  | enforced (added : List L)

section Enforcement
variable {K : Type} (candidates : List L) (check : Hierarchy I S D → Bool)
  (protect : K → Hierarchy I S D → Bool) (cases : List K)

/-- A solution adds only supplied candidates, preserving every named case. -/
def CanEnforce : Prop :=
  ∃ added, added.Sublist candidates ∧
    plan.EnforcesTreeRule test rules accept layouts check (cases.map protect) (required ++ added)

private def attempt (ks : List K) :=
  plan.enforceTreeRule test rules required candidates layouts check cost accept (ks.map protect)

/-- Check the fixed requirements first. On a failed search, isolate a
sublist of protected cases that cannot coexist under any sufficient additions. -/
def diagnoseEnforcement (required candidates : List L) (layouts : List (List (List S)))
    (check : Hierarchy I S D → Bool) (protect : K → Hierarchy I S D → Bool)
    (cases : List K) (cost : L → Nat := fun _ => 0)
    (accept : Hierarchy I S D → Bool := fun _ => true) : EnforcementDiagnosis I S D L K :=
  let solve := plan.attempt test rules accept cost required layouts candidates check protect
  let finish := fun x =>
    match solve cases with
    | some added => EnforcementDiagnosis.enforced added
    | none =>
      let core := Assignment.isolate (fun ks => (solve ks).isSome) cases
      if core.isEmpty then .insufficient x else .conflict core
  match plan.auditTreeRule test rules required layouts check accept with
  | .duplicateIds => .duplicateIds
  | .invalidLayout ps => .invalidLayout ps
  | .infeasible => .infeasible
  | .never x => .noPassing x
  | .always x | .mixed x _ => finish x

private theorem attempt_iff (ids : (plan.catalog.map Asset.id).Nodup)
    (valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup) (ks : List K) :
    (plan.attempt test rules accept cost required layouts candidates check protect ks).isSome ↔
      plan.CanEnforce test rules accept required layouts candidates check protect ks := by
  have spec := plan.enforceTreeRule_spec test rules accept cost required layouts check
    (ks.map protect) candidates
  unfold attempt
  cases found : plan.enforceTreeRule test rules required candidates layouts check cost accept
      (ks.map protect) <;> rw [found] at spec
  · exact iff_of_false (by simp) fun ⟨_,sub,works⟩ => spec ⟨ids,valid⟩ _ sub works
  · exact iff_of_true rfl ⟨_,spec.2.1,spec.2.2.1⟩

theorem CanEnforce.weaken {xs ys : List K} (sub : xs.Sublist ys)
    (ok : plan.CanEnforce test rules accept required layouts candidates check protect ys) :
    plan.CanEnforce test rules accept required layouts candidates check protect xs := by
  obtain ⟨added,legal,forced,live,kept⟩ := ok
  exact ⟨added,legal,forced,live,fun k mem => kept k ((sub.map protect).subset mem)⟩

/-- A conflict is impossible even on its own, while every proper sublist
admits a solution. Insufficient candidates fail with no protection at all. -/
theorem diagnoseEnforcement_spec :
    let eligible := plan.AdmittedTree test rules required accept layouts
    let possible := plan.CanEnforce test rules accept required layouts candidates check protect
    match plan.diagnoseEnforcement test rules required candidates layouts check protect cases cost accept with
    | .duplicateIds => ¬(plan.catalog.map Asset.id).Nodup
    | .invalidLayout ps => ps ∈ layouts ∧ ¬(ClosedPaths ps ∧ ps.Nodup)
    | .infeasible => ∀ y, ¬eligible y
    | .noPassing x => eligible x ∧ ∀ y, eligible y → check y.parts = false
    | .insufficient x => eligible x ∧ check x.parts ∧ ¬possible []
    | .conflict core => core.Sublist cases ∧ core ≠ [] ∧ ¬possible cases ∧ ¬possible core ∧
        ∀ ks, ks.Sublist core → ks.length < core.length → possible ks
    | .enforced added =>
      plan.enforceTreeRule test rules required candidates layouts check cost accept
        (cases.map protect) = some added := by
  intro eligible possible
  let solve := plan.attempt test rules accept cost required layouts candidates check protect
  have audit := plan.auditTreeRule_spec test rules required accept layouts check
  unfold diagnoseEnforcement
  dsimp only
  cases h : plan.auditTreeRule test rules required layouts check accept <;> rw [h] at audit
  case duplicateIds => exact audit
  case invalidLayout => exact audit
  case infeasible => exact fun y ok => audit _ ok.1 ⟨_,ok.2.2⟩
  case never => exact audit
  case' always x =>
    have pass := audit.2 x audit.1
    have witness : eligible x := audit.1
    clear audit
  case' mixed x y =>
    have pass := audit.2.1
    have witness : eligible x := audit.1
    clear audit
  all_goals
    have ready : (plan.catalog.map Asset.id).Nodup ∧
        ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup := by
      unfold auditTreeRule at h
      split at h
      · rename_i ids
        split at h
        · contradiction
        · rename_i good
          exact ⟨ids,by simpa [← goodLayout_iff] using List.find?_eq_none.mp good⟩
      · contradiction
    have exactCheck : ∀ ks, (solve ks).isSome ↔ possible ks :=
      plan.attempt_iff test rules accept cost required layouts candidates check protect ready.1 ready.2
    have down : ∀ {xs ys}, ys.Sublist xs → possible xs → possible ys :=
      fun sub => CanEnforce.weaken plan test rules accept required layouts candidates check protect sub
    dsimp only
    cases found : plan.attempt test rules accept cost required layouts candidates check protect cases with
    | some added => exact found
    | none =>
      have bad : ¬ possible cases := fun ok => by
        have hit := (exactCheck cases).mpr ok
        simp [solve,found] at hit
      obtain ⟨sub,no,smaller⟩ :=
        Assignment.isolate_spec (fun ks => (solve ks).isSome) possible exactCheck down cases bad
      unfold solve at sub no smaller
      generalize eq : Assignment.isolate (fun ks =>
        (plan.attempt test rules accept cost required layouts candidates check protect ks).isSome)
        cases = core at sub no smaller ⊢
      cases core with
      | nil => exact ⟨witness,pass,no⟩
      | cons k ks => exact ⟨sub,List.cons_ne_nil _ _,bad,no,smaller⟩

end Enforcement
end Gamelib.AssetPlan
