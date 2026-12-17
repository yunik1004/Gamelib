import Gamelib.Presentation.Hierarchy.Diagnosis.Search

namespace Gamelib.AssetPlan

variable {I S D R L : Type} [DecidableEq S] [DecidableEq I]
  (plan : AssetPlan I (List S) D) (test : R → Asset I D → Bool)
  (paths : List (List S)) (rules : L → TreeRules I S D R) (labels : List L)
  (accept : Hierarchy I S D → Bool)

variable (cost : L → Nat) (required prefs : List L)

variable (layouts : List (List (List S)))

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
  (plan.findTree? test rules old (plan.uncheckedLayouts rules layouts old new)
    (fun p => accept p && !(new.all fun l => holds l p))).map fun x =>
      (x,TreeRules.missed test rules new x.parts)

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
  have spec := plan.findTree?_of_valid test rules old pending passes ids
    (fun ps mem => valid ps (List.mem_filter.mp mem).1)
  unfold differenceWitness
  by_cases included : new ⊆ old
  · rw [ite_eq_left included]
    rintro x ⟨mem,clean,bs,fit,eq,pass,all⟩
    exact ⟨mem,clean,bs,fit,eq,pass,fun l m => all l (included m)⟩
  rw [ite_eq_right included]
  change plan.TreeDifference test rules accept layouts old new
    ((plan.findTree? test rules old pending passes).map _)
  cases found : plan.findTree? test rules old pending passes with
  | none =>
    rw [found] at spec
    intro x hx
    by_cases covered : plan.coversLayout rules old new x.paths
    · exact plan.covered_layout test rules accept layouts old new covered hx
    obtain ⟨mem,clean,ok⟩ := hx
    refine ⟨mem,clean,(plan.satisfies_iff_meetsTreeRules test x.paths rules new accept x.parts).mp
      ⟨((plan.satisfies_iff_meetsTreeRules test x.paths rules old accept x.parts).mpr ok).1,?_⟩⟩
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
        ((plan.satisfies_iff_meetsTreeRules test x.paths rules new accept x.parts).mpr hit.2.2).2)
    · intro empty
      apply fail
      change new.filter (fun l => !holds l x.parts) = [] at empty
      simpa [List.filter_eq_nil_iff,List.all_eq_true] using empty

/-- Compare the complete sets of admitted assemblies under two label lists.
The catalog, layouts and admission check stay fixed. Invalid inputs return none. -/
def compareTreeRules (old new : List L) (layouts : List (List (List S)))
    (accept : Hierarchy I S D → Bool := fun _ => true) : Option (TreeRuleChange I S D L) :=
  if (plan.catalog.map Asset.id).Nodup ∧ layouts.all validLayout then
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
  by_cases h : (plan.catalog.map Asset.id).Nodup ∧ layouts.all validLayout
  · rw [ite_eq_left h]
    have ready : valid := by simpa only [List.all_eq_true,validLayout_iff] using h
    exact ⟨ready,plan.differenceWitness_spec test rules accept layouts old new ready.1 ready.2,
      plan.differenceWitness_spec test rules accept layouts new old ready.1 ready.2⟩
  · rw [ite_eq_right h]
    simpa only [List.all_eq_true,validLayout_iff] using h

end Comparison

end Gamelib.AssetPlan
