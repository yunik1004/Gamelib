import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Charge
import Gamelib.Presentation.Attribution.Slack
import Gamelib.Presentation.Attribution.Adjustment

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Sum the necessary early and late changes once per offset entry. -/
def totalSlack (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) (owners : List Nat) :=
  sumBy (fun o =>
    let b := o.required trace owners
    b.early + b.late) offsets

private theorem sum_mono {A : Type} (items : List A) (f g : A → Nat)
    (le : ∀ a ∈ items, f a ≤ g a) : (items.map f).sum ≤ (items.map g).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le a (by simp)) (ih fun b hb => le b (by simp [hb]))

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
theorem totalSlack_mono (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (pre rest : List Nat) :
    totalSlack trace offsets pre ≤ totalSlack trace offsets (pre ++ rest) := by
  unfold totalSlack
  apply sum_mono
  intro o _
  have h := o.required_mono trace pre rest
  exact Nat.add_le_add h.1 h.2

/-- Independent prices for admitting earlier and later targets. -/
structure SlackPrice where
  early : Charge := .linear 1
  late : Charge := .linear 1

section Prices
variable (price : Offset → SlackPrice)

/-- Charge once per offset for the minimum extensions required by these owners. -/
def slackCost (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (price : Offset → SlackPrice) (owners : List Nat) :=
  sumBy (fun o =>
    let b := o.required trace owners
    (price o).early.cost b.early + (price o).late.cost b.late) offsets

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
theorem slackCost_unit (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    slackCost trace offsets (fun _ => {}) = totalSlack trace offsets := by
  funext owners
  simp [slackCost,totalSlack,Charge.linear]

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
theorem slackCost_mono (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (price : Offset → SlackPrice) (pre rest : List Nat) :
    slackCost trace offsets price pre ≤ slackCost trace offsets price (pre ++ rest) := by
  unfold slackCost
  apply sum_mono
  intro o _
  have h := o.required_mono trace pre rest
  exact Nat.add_le_add ((price o).early.mono h.1) ((price o).late.mono h.2)

private def leastTotal (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets allowed : List Offset) : Option (Nat × List Nat) :=
  if (plan.assignmentIssues through trace).isEmpty && offsets.all (Offset.valid plan.rules.length) then
    ((plan.matching trace).minimizePairsWith (offsetCheck trace allowed)
      (slackCost trace offsets price) (slackCost trace offsets price) (slackCost_mono trace offsets price)).map Prod.swap
  else none

private theorem leastTotal_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets allowed : List Offset) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    let fits := (plan.matching trace).acceptsPairs (offsetCheck trace allowed)
    match plan.leastTotal price through trace offsets allowed with
    | none => ¬ (valid ∧ plan.CanSync trace allowed)
    | some (n,xs) => valid ∧ fits xs ∧ n = slackCost trace offsets price xs ∧
        ∀ ys, fits ys → n ≤ slackCost trace offsets price ys := by
  unfold leastTotal
  simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true]
  by_cases valid : plan.assignmentIssues through trace = [] ∧
      ∀ o ∈ offsets, o.valid plan.rules.length
  · rw [ite_eq_left valid]
    have spec := (plan.matching trace).minimizePairsWith_spec (offsetCheck trace allowed)
      (slackCost trace offsets price) (slackCost trace offsets price) (slackCost_mono trace offsets price)
    cases h : (plan.matching trace).minimizePairsWith (offsetCheck trace allowed)
        (slackCost trace offsets price) (slackCost trace offsets price) (slackCost_mono trace offsets price) with
    | none =>
      rw [h] at spec
      exact fun ⟨_,xs,ok⟩ => spec xs ok
    | some pair =>
      obtain ⟨xs,n⟩ := pair
      rw [h] at spec
      exact ⟨valid,spec⟩
  · rw [ite_eq_right valid]
    exact fun v => valid v.1

/-- Minimize the cost of changes across all offsets and assignments without endpoint caps. -/
def minimumSlackCost (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :=
  plan.leastTotal price through trace offsets []

theorem minimumSlackCost_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.minimumSlackCost price through trace offsets with
    | none => ¬ (valid ∧ plan.CanSync trace [])
    | some (n,xs) => valid ∧ (plan.matching trace).accepts xs ∧
        n = slackCost trace offsets price xs ∧
        ∀ ys, (plan.matching trace).accepts ys → n ≤ slackCost trace offsets price ys := by
  have spec := plan.leastTotal_spec price through trace offsets []
  unfold minimumSlackCost
  cases h : plan.leastTotal price through trace offsets [] with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨xs,n⟩ := pair
    rw [h] at spec
    refine ⟨spec.1,(Bool.and_eq_true_iff.mp spec.2.1).1,spec.2.2.1,?_⟩
    intro ys ok
    apply spec.2.2.2
    exact (plan.accepts_extensions_iff trace ys ok ([] : List Offset) id
      (fun _ => 0) (fun _ => 0) (by simp)).mpr (by simp)

/-- Minimize the cost of endpoint changes within the individual early and late limits. -/
def minimumSlackCostWithin (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :=
  plan.leastTotal price through trace (bs.map OffsetBudget.offset) (bs.map OffsetBudget.full)

theorem minimumSlackCostWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ b ∈ bs, b.offset.valid plan.rules.length
    let fits := (plan.matching trace).acceptsPairs (offsetCheck trace (bs.map OffsetBudget.full))
    let cost := slackCost trace (bs.map OffsetBudget.offset) price
    match plan.minimumSlackCostWithin price through trace bs with
    | none => ¬ (valid ∧ plan.CanSync trace (bs.map OffsetBudget.full))
    | some (n,xs) => valid ∧ fits xs ∧ n = cost xs ∧ ∀ ys, fits ys → n ≤ cost ys := by
  simpa only [minimumSlackCostWithin,List.forall_mem_map] using
    plan.leastTotal_spec price through trace (bs.map OffsetBudget.offset) (bs.map OffsetBudget.full)

/-- Even if another assignment uses different extensions, its total cannot be smaller. -/
theorem minimumSlackCostWithin_le {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {bs : List OffsetBudget} {n : Nat} {owners : List Nat}
    (hit : plan.minimumSlackCostWithin price through trace bs = some (n,owners))
    (early late : OffsetBudget → Nat)
    (limits : ∀ b ∈ bs, early b ≤ b.early ∧ late b ≤ b.late)
    (works : plan.CanSync trace (bs.map fun b => b.offset.extend (early b) (late b))) :
    n ≤ (bs.map fun b => (price b.offset).early.cost (early b) + (price b.offset).late.cost (late b)).sum := by
  have spec := plan.minimumSlackCostWithin_spec price through trace bs
  rw [hit] at spec
  obtain ⟨ys,ok⟩ := works
  have valid : ∀ b ∈ bs, b.offset.source ≠ b.offset.target := by
    intro b hb
    have h := spec.1.2 b hb
    simp [Offset.valid] at h
    exact h.2
  have iff := plan.accepts_extensions_iff trace ys (Bool.and_eq_true_iff.mp ok).1 bs
    OffsetBudget.offset
  have need := (iff early late valid).mp ok
  have full := (iff OffsetBudget.early OffsetBudget.late valid).mpr fun b hb =>
    ⟨Nat.le_trans (need b hb).1 (limits b hb).1,Nat.le_trans (need b hb).2 (limits b hb).2⟩
  apply Nat.le_trans (spec.2.2.2 ys full)
  simp only [slackCost,sumBy_eq,List.map_map,Function.comp_def]
  exact sum_mono _ _ _ fun b hb => Nat.add_le_add
    ((price b.offset).early.mono (need b hb).1) ((price b.offset).late.mono (need b hb).2)

/-- A change in ticks and its separate charges for the two endpoints. -/
structure SlackChange where
  change : OffsetBudget
  earlyCost : Nat
  lateCost : Nat

/-- One owner per cue and one change per input offset, both in input order. -/
structure SlackRepair where
  owners : List Nat
  changes : List SlackChange

def SlackRepair.total (r : SlackRepair) :=
  sumBy (fun row => row.earlyCost + row.lateCost) r.changes

def SlackRepair.repaired (r : SlackRepair) :=
  r.changes.map fun row => row.change.full

def SlackRepair.ofOwners (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (owners : List Nat) : SlackRepair :=
  ⟨owners,offsets.map fun o =>
    let b := o.required trace owners
    ⟨b,(price o).early.cost b.early,(price o).late.cost b.late⟩⟩

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
theorem SlackRepair.total_ofOwners (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (owners : List Nat) :
    (ofOwners price trace offsets owners).total = slackCost trace offsets price owners := by
  simp [ofOwners,total,slackCost,Function.comp_def]

theorem accepts_repaired (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (owners : List Nat) (accepted : (plan.matching trace).accepts owners)
    (valid : ∀ o ∈ offsets, o.valid plan.rules.length) :
    (plan.matching trace).acceptsPairs
      (offsetCheck trace (SlackRepair.ofOwners price trace offsets owners).repaired) owners := by
  simp only [SlackRepair.ofOwners,SlackRepair.repaired,List.map_map,Function.comp_def]
  exact (plan.accepts_extensions_iff trace owners accepted offsets id
    (fun o => (o.required trace owners).early) (fun o => (o.required trace owners).late)
    (by
      intro o mem
      have h := valid o mem
      simp [Offset.valid] at h
      exact h.2)).mpr (fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)

/-- Return a least-cost repair with a price breakdown for every offset. -/
def repairSlack? (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :=
  (plan.minimumSlackCost price through trace offsets).map fun result =>
    SlackRepair.ofOwners price trace offsets result.2

theorem repairSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    match plan.repairSlack? price through trace offsets with
    | none => plan.minimumSlackCost price through trace offsets = none
    | some r =>
      plan.minimumSlackCost price through trace offsets = some (r.total,r.owners) ∧
      r = SlackRepair.ofOwners price trace offsets r.owners ∧
      (plan.matching trace).acceptsPairs (offsetCheck trace r.repaired) r.owners := by
  have spec := plan.minimumSlackCost_spec price through trace offsets
  unfold repairSlack?
  cases h : plan.minimumSlackCost price through trace offsets with
  | none => rfl
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    rw [h] at spec
    exact ⟨by simp only [SlackRepair.total_ofOwners,spec.2.2.1]; rfl,
      rfl,plan.accepts_repaired price trace offsets xs spec.2.1 spec.1.2⟩

/-- Keep each change within its own early and late allowances. -/
def repairSlackWithin? (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :=
  (plan.minimumSlackCostWithin price through trace bs).map fun result =>
    SlackRepair.ofOwners price trace (bs.map OffsetBudget.offset) result.2

theorem repairSlackWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    match plan.repairSlackWithin? price through trace bs with
    | none => plan.minimumSlackCostWithin price through trace bs = none
    | some r =>
      plan.minimumSlackCostWithin price through trace bs = some (r.total,r.owners) ∧
      r = SlackRepair.ofOwners price trace (bs.map OffsetBudget.offset) r.owners ∧
      (plan.matching trace).acceptsPairs (offsetCheck trace r.repaired) r.owners ∧
      ∀ b ∈ bs, (b.offset.required trace r.owners).early ≤ b.early ∧
        (b.offset.required trace r.owners).late ≤ b.late := by
  have spec := plan.minimumSlackCostWithin_spec price through trace bs
  unfold repairSlackWithin?
  cases h : plan.minimumSlackCostWithin price through trace bs with
  | none => rfl
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    rw [h] at spec
    have accepted := (Bool.and_eq_true_iff.mp spec.2.1).1
    refine ⟨?_,rfl,plan.accepts_repaired price trace _ xs accepted
      (List.forall_mem_map.mpr spec.1.2),?_⟩
    · simp only [SlackRepair.total_ofOwners,spec.2.2.1]
      rfl
    · exact (plan.accepts_extensions_iff trace xs accepted bs OffsetBudget.offset
        OffsetBudget.early OffsetBudget.late (by
          intro b mem
          have valid := spec.1.2 b mem
          simp [Offset.valid] at valid
          exact valid.2)).mp spec.2.1

/-- Minimize the largest endpoint change, then the total price. -/
def repairAtMinimumSlack? (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) : Option (Nat × SlackRepair) := do
  let n ← plan.minimumSlack through trace offsets
  let r ← plan.repairSlackWithin? price through trace (offsets.map fun o => ⟨o,n,n⟩)
  return (n,r)

/-- Minimize the largest change and then the price, retaining individual caps. -/
def repairAtMinimumSlackWithin? (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) : Option (Nat × SlackRepair) := do
  let n ← plan.minimumSlackWithin through trace bs
  let limits := bs.map fun b => { b with early := min n b.early, late := min n b.late }
  let r ← plan.repairSlackWithin? price through trace limits
  return (n,r)

private theorem repairAtLimits (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) (clean : plan.assignmentIssues through trace = [])
    (valid : ∀ b ∈ bs, b.offset.valid plan.rules.length)
    (works : plan.CanSync trace (bs.map OffsetBudget.full)) :
    ∃ r, plan.repairSlackWithin? price through trace bs = some r ∧
      (plan.matching trace).acceptsPairs (offsetCheck trace r.repaired) r.owners ∧
      (plan.matching trace).acceptsPairs (offsetCheck trace (bs.map OffsetBudget.full)) r.owners ∧
      ∀ ys, (plan.matching trace).acceptsPairs (offsetCheck trace (bs.map OffsetBudget.full)) ys →
        r.total ≤ slackCost trace (bs.map OffsetBudget.offset) price ys := by
  have detail := plan.repairSlackWithin_spec price through trace bs
  have spec := plan.minimumSlackCostWithin_spec price through trace bs
  cases h : plan.repairSlackWithin? price through trace bs <;> rw [h] at detail
  · rw [detail] at spec
    exact (spec ⟨⟨clean,valid⟩,works⟩).elim
  · rw [detail.1] at spec
    exact ⟨_,rfl,detail.2.2.1,spec.2.1,spec.2.2.2⟩

theorem repairAtMinimumSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    match plan.repairAtMinimumSlack? price through trace offsets with
    | none => plan.minimumSlack through trace offsets = none
    | some (n,r) =>
      let fits := (plan.matching trace).acceptsPairs (offsetCheck trace (offsets.map (Offset.widen n)))
      plan.minimumSlack through trace offsets = some n ∧
      plan.repairSlackWithin? price through trace (offsets.map fun o => ⟨o,n,n⟩) = some r ∧
      (plan.matching trace).acceptsPairs (offsetCheck trace r.repaired) r.owners ∧
      fits r.owners ∧ ∀ ys, fits ys → r.total ≤ slackCost trace offsets price ys := by
  have spec := plan.minimumSlack_spec through trace offsets
  unfold repairAtMinimumSlack?
  cases h : plan.minimumSlack through trace offsets with
  | none => rfl
  | some n =>
    rw [h] at spec
    have ok := (spec.2 n).mpr (Nat.le_refl _)
    obtain ⟨r,hit,pass,best⟩ := plan.repairAtLimits price through trace
      (offsets.map fun o => ⟨o,n,n⟩) spec.1.1 (List.forall_mem_map.mpr spec.1.2)
      (by rw [List.map_map]; exact ok)
    simp only [bind,Option.bind,hit]
    refine ⟨rfl,hit,pass,?_⟩
    simp only [List.map_map,Function.comp_def,show offsets.map (fun x => x) = offsets from List.map_id offsets] at best
    exact best

theorem repairAtMinimumSlackWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    match plan.repairAtMinimumSlackWithin? price through trace bs with
    | none => plan.minimumSlackWithin through trace bs = none
    | some (n,r) =>
      let fits := (plan.matching trace).acceptsPairs (offsetCheck trace (bs.map (OffsetBudget.apply n)))
      plan.minimumSlackWithin through trace bs = some n ∧
      plan.repairSlackWithin? price through trace
        (bs.map fun b => { b with early := min n b.early, late := min n b.late }) = some r ∧
      (plan.matching trace).acceptsPairs (offsetCheck trace r.repaired) r.owners ∧
      fits r.owners ∧ ∀ ys, fits ys →
        r.total ≤ slackCost trace (bs.map OffsetBudget.offset) price ys := by
  have spec := plan.minimumSlackWithin_spec through trace bs
  unfold repairAtMinimumSlackWithin?
  cases h : plan.minimumSlackWithin through trace bs with
  | none => rfl
  | some n =>
    rw [h] at spec
    have ok := (spec.2 n).mpr (Nat.le_refl _)
    obtain ⟨r,hit,pass,best⟩ := plan.repairAtLimits price through trace
      (bs.map fun b => { b with early := min n b.early, late := min n b.late })
      spec.1.1 (List.forall_mem_map.mpr spec.1.2)
      (by rw [List.map_map]; exact ok)
    simp only [bind,Option.bind,hit]
    refine ⟨rfl,hit,pass,?_⟩
    simp only [List.map_map,Function.comp_def] at best
    exact best

end Prices

/-- Minimize the total change across all offsets and assignments without endpoint caps. -/
def minimumTotalSlack (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :=
  plan.minimumSlackCost (fun _ => {}) through trace offsets

theorem minimumTotalSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.minimumTotalSlack through trace offsets with
    | none => ¬ (valid ∧ plan.CanSync trace [])
    | some (n,xs) => valid ∧ (plan.matching trace).accepts xs ∧
        n = totalSlack trace offsets xs ∧
        ∀ ys, (plan.matching trace).accepts ys → n ≤ totalSlack trace offsets ys := by
  simpa only [minimumTotalSlack,slackCost_unit] using
    plan.minimumSlackCost_spec (fun _ => {}) through trace offsets

/-- Minimize the sum of endpoint changes within the individual early and late limits. -/
def minimumTotalSlackWithin (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :=
  plan.minimumSlackCostWithin (fun _ => {}) through trace bs

theorem minimumTotalSlackWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ b ∈ bs, b.offset.valid plan.rules.length
    let fits := (plan.matching trace).acceptsPairs (offsetCheck trace (bs.map OffsetBudget.full))
    let cost := totalSlack trace (bs.map OffsetBudget.offset)
    match plan.minimumTotalSlackWithin through trace bs with
    | none => ¬ (valid ∧ plan.CanSync trace (bs.map OffsetBudget.full))
    | some (n,xs) => valid ∧ fits xs ∧ n = cost xs ∧ ∀ ys, fits ys → n ≤ cost ys := by
  simpa only [minimumTotalSlackWithin,slackCost_unit] using
    plan.minimumSlackCostWithin_spec (fun _ => {}) through trace bs

/-- Even if another assignment uses different extensions, its total cannot be smaller. -/
theorem minimumTotalSlackWithin_le {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {bs : List OffsetBudget} {n : Nat} {owners : List Nat}
    (hit : plan.minimumTotalSlackWithin through trace bs = some (n,owners))
    (early late : OffsetBudget → Nat)
    (limits : ∀ b ∈ bs, early b ≤ b.early ∧ late b ≤ b.late)
    (works : plan.CanSync trace (bs.map fun b => b.offset.extend (early b) (late b))) :
    n ≤ (bs.map fun b => early b + late b).sum := by
  simpa [Charge.linear] using
    plan.minimumSlackCostWithin_le (fun _ => {}) hit early late limits works

section Partial
variable (price : Offset → SlackPrice) (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))

private def pricedCauses (targets allowed : List Offset) :=
  let cost := slackCost trace targets price
  (plan.cheapestExplanation? through trace allowed cost (slackCost_mono trace targets price)).map
    fun (_,xs) => (xs,SlackRepair.ofOwners price trace targets (xs.map Prod.snd))

private theorem pricedCauses_spec (targets allowed : List Offset)
    (valid : (∀ o ∈ allowed, o.valid plan.rules.length) → ∀ o ∈ targets, o.valid plan.rules.length) :
    match plan.pricedCauses price through trace targets allowed with
    | none => ∀ xs, ¬ plan.ExplainsWith through trace allowed xs
    | some (xs,r) =>
      r = SlackRepair.ofOwners price trace targets (xs.map Prod.snd) ∧
      plan.ExplainsWith through trace allowed xs ∧ plan.ExplainsWith through trace r.repaired xs ∧
      ∀ ys, plan.ExplainsWith through trace allowed ys →
        r.total ≤ slackCost trace targets price (ys.map Prod.snd) := by
  let cost := slackCost trace targets price
  have spec := plan.cheapestExplanation_spec through trace allowed cost (slackCost_mono trace targets price)
  unfold pricedCauses
  dsimp only
  cases h : plan.cheapestExplanation? through trace allowed cost (slackCost_mono trace targets price) with
  | none =>
    rw [h] at spec
    exact spec
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    rw [h] at spec
    obtain ⟨fits,rfl,best⟩ := spec
    refine ⟨rfl,fits,?_,?_⟩
    · simpa only [SlackRepair.repaired,SlackRepair.ofOwners,causeAdjustments,List.map_map,
        Function.comp_def] using plan.explains_adjusted fits.1 targets (valid fits.2.1)
    · simpa only [SlackRepair.total_ofOwners] using best

/-- Choose the least expensive cause assignment under the given endpoint caps. -/
def repairCausesWithin? (bs : List OffsetBudget) :=
  plan.pricedCauses price through trace (bs.map OffsetBudget.offset) (bs.map OffsetBudget.full)

theorem repairCausesWithin_spec (bs : List OffsetBudget) :
    match plan.repairCausesWithin? price through trace bs with
    | none => ∀ xs, ¬ plan.ExplainsWith through trace (bs.map OffsetBudget.full) xs
    | some (xs,r) =>
      r = SlackRepair.ofOwners price trace (bs.map OffsetBudget.offset) (xs.map Prod.snd) ∧
      plan.ExplainsWith through trace (bs.map OffsetBudget.full) xs ∧
      plan.ExplainsWith through trace r.repaired xs ∧
      ∀ ys, plan.ExplainsWith through trace (bs.map OffsetBudget.full) ys →
        r.total ≤ slackCost trace (bs.map OffsetBudget.offset) price (ys.map Prod.snd) :=
  plan.pricedCauses_spec price through trace _ _ (by
    simp only [List.forall_mem_map]; exact fun h => h)

/-- Minimize the largest endpoint change first. Break ties by total price. -/
def repairCausesAtMinimum? (offsets : List Offset) := do
  let (n,_) ← plan.minimumCauseSlack through trace offsets
  let result ← plan.pricedCauses price through trace offsets (offsets.map (Offset.widen n))
  return (n,result)

theorem repairCausesAtMinimum_spec (offsets : List Offset) :
    match plan.repairCausesAtMinimum? price through trace offsets with
    | none => ¬ ((∀ o ∈ offsets, o.valid plan.rules.length) ∧ ∃ xs, plan.Explains through trace xs)
    | some (n,xs,r) =>
      r = SlackRepair.ofOwners price trace offsets (xs.map Prod.snd) ∧
      plan.ExplainsWith through trace r.repaired xs ∧
      plan.ExplainsWith through trace (offsets.map (Offset.widen n)) xs ∧
      (∀ k, (∃ ys, plan.ExplainsWith through trace (offsets.map (Offset.widen k)) ys) ↔ n ≤ k) ∧
      ∀ ys, plan.ExplainsWith through trace (offsets.map (Offset.widen n)) ys →
        r.total ≤ slackCost trace offsets price (ys.map Prod.snd) := by
  have first := plan.minimumCauseSlack_spec through trace offsets
  unfold repairCausesAtMinimum?
  cases h : plan.minimumCauseSlack through trace offsets with
  | none =>
    rw [h] at first
    exact first
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    rw [h] at first
    have second := plan.pricedCauses_spec price through trace offsets (offsets.map (Offset.widen n))
      (by simp only [List.forall_mem_map]; exact fun h => h)
    cases res : plan.pricedCauses price through trace offsets (offsets.map (Offset.widen n)) with
    | none =>
      rw [res] at second
      exact (second xs first.1).elim
    | some out =>
      obtain ⟨ys,r⟩ := out
      rw [res] at second
      simp only [Option.bind_eq_bind,Option.bind_some,res,pure]
      exact ⟨second.1,second.2.2.1,second.2.1,first.2,second.2.2.2⟩

end Partial

end Gamelib.CuePlan
