import Gamelib.Core.Foundation.Sum
import Gamelib.Verification.Assignment.Isolation
import Gamelib.Core.SublistCost
import Gamelib.Core.SublistCost.Length
import Gamelib.Presentation.Hierarchy.Diagnosis.Search

namespace Gamelib.AssetPlan

variable {I S D R L : Type} [DecidableEq S] [DecidableEq I]
  (plan : AssetPlan I (List S) D) (test : R → Asset I D → Bool)
  (paths : List (List S)) (rules : L → TreeRules I S D R) (labels : List L)
  (accept : Hierarchy I S D → Bool)

variable (cost : L → Nat) (required prefs : List L)

variable (layouts : List (List (List S)))

/-- Outcomes for a rule checked across alternative layouts. -/
inductive TreeAudit (I S D : Type) where
  | duplicateIds
  | invalidLayout (paths : List (List S))
  | infeasible
  | always (pass : TreeExample I S D)
  | never (fail : TreeExample I S D)
  | mixed (pass fail : TreeExample I S D)

/-- Search all layouts for a witness and then for an opposite verdict.
Validate catalog IDs and all layouts before searching. -/
def auditTreeRule (layouts : List (List (List S))) (check : Hierarchy I S D → Bool)
    (accept : Hierarchy I S D → Bool := fun _ => true) : TreeAudit I S D :=
  if (plan.catalog.map Asset.id).Nodup then
    match layouts.find? (fun ps => !validLayout ps) with
    | some ps => .invalidLayout ps
    | none =>
      match plan.findTree? test rules labels layouts accept with
      | none => .infeasible
      | some x =>
        let verdict := check x.parts
        match plan.findTree? test rules labels layouts (fun p => accept p && check p != verdict) with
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
    cases bad : layouts.find? (fun ps => !validLayout ps) with
    | some ps =>
      refine ⟨List.mem_of_find?_eq_some bad,?_⟩
      simpa [← validLayout_iff] using List.find?_some bad
    | none =>
      have valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup := by
        simpa [← validLayout_iff] using List.find?_eq_none.mp bad
      have first := plan.findTree?_of_valid test rules labels layouts accept ids valid
      cases h : plan.findTree? test rules labels layouts accept with
      | none => rw [h] at first; exact first
      | some x =>
        rw [h] at first
        let opposite := fun p => accept p && check p != check x.parts
        have second := plan.findTree?_of_valid test rules labels layouts opposite ids valid
        dsimp only
        cases other : plan.findTree? test rules labels layouts opposite with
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
    let fails := fun ls => (plan.findTree? test rules ls layouts opposite).isSome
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
        exact ⟨ids,by simpa [← validLayout_iff] using List.find?_eq_none.mp good⟩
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
    (plan.findTree? test rules ls layouts (fun p => accept p && check p != b)).isSome ↔
      ∃ y, plan.AdmittedTree test rules ls accept layouts y ∧ check y.parts ≠ b := by
  let opposite := fun p => accept p && check p != b
  have spec := plan.findTree?_of_valid test rules ls layouts opposite ids valid
  change (plan.findTree? test rules ls layouts opposite).isSome ↔ _
  cases h : plan.findTree? test rules ls layouts opposite with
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
  let fails := fun ls => (plan.findTree? test rules ls layouts opposite).isSome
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

private def sufficient (check : Hierarchy I S D → Bool) (v : Bool) (ls : List L) :=
  !(plan.findTree? test rules ls layouts (fun p => accept p && check p != v)).isSome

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
    let price := SublistCost.costThenLength cost labels.length
    let result := SublistCost.cheapestUpward? price labels
      (plan.sufficient test rules accept layouts check v) (sumBy price labels)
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
    let price := SublistCost.costThenLength cost labels.length
    let enough := plan.sufficient test rules accept layouts check b
    have exactCheck := plan.sufficient_iff test rules accept layouts check b ids valid
    have best := SublistCost.cheapest_spec price labels enough (labels.map price).sum
    simp only [SublistCost.cheapestUpward_eq,sumBy_eq]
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
          (SublistCost.costThenLength_le_iff cost sub.length_le ysSub.length_le).mp
          (opt ys ysSub ((exactCheck ys).mpr pass))⟩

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
    (plan.findTree? test rules ls layouts (fun p => accept p && k p != false)).isSome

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
  if h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all validLayout then
    have valid : ∀ ps ∈ layouts, ClosedPaths ps ∧ ps.Nodup :=
      fun ps mem => (validLayout_iff ps).mp (List.all_eq_true.mp h.2 ps mem)
    let price := SublistCost.costThenLength cost candidates.length
    SublistCost.cheapestBetween? price candidates
      (fun ls => plan.sufficient test rules accept layouts check true (required ++ ls))
      (fun ls => plan.retains test rules accept layouts keep (required ++ ls))
      (sumBy price candidates)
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
  by_cases h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all validLayout
  · rw [dite_eq_left h]
    have ready : valid := by simpa only [List.all_eq_true,validLayout_iff] using h
    let price := SublistCost.costThenLength cost candidates.length
    let ok := fun ls => plan.sufficient test rules accept layouts check true (required ++ ls) &&
      plan.retains test rules accept layouts keep (required ++ ls)
    have iffOk (ls) : ok ls ↔ works ls := by
      unfold ok
      rw [Bool.and_eq_true,plan.sufficient_iff test rules accept layouts check true h.1 ready.2,
        plan.retains_iff test rules accept layouts keep h.1 ready.2]
      rfl
    simp only [SublistCost.cheapestBetween_eq,sumBy_eq]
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
        (SublistCost.costThenLength_le_iff cost sub.length_le ysSub.length_le).mp
          (opt ys ysSub ((iffOk ys).mpr good))⟩
  · rw [dite_eq_right h]
    intro ready
    exact (h ⟨ready.1,List.all_eq_true.mpr fun ps mem =>
      (validLayout_iff ps).mpr (ready.2 ps mem)⟩).elim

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
          exact ⟨ids,by simpa [← validLayout_iff] using List.find?_eq_none.mp good⟩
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
