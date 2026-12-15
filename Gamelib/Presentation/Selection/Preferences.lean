import Gamelib.Verification.Assignment.Optimization
import Gamelib.Verification.Assignment.Impact
import Gamelib.Presentation.Selection.Basic
import Gamelib.Presentation.Selection.Counts
import Gamelib.Verification.Repair

namespace Gamelib
namespace AssetPlan

variable {I S D R : Type} (plan : AssetPlan I S D) [DecidableEq I] [DecidableEq S]

section Counts
variable (root : Asset I D) (slots : List S) (rule : R → Assignment.CountRule (S × Asset I D))
variable (cost : R → Nat)

/-- Build a valid assembly with minimum total penalty for missed count preferences.
The final check and required counts remain mandatory. -/
def repairCounts (required prefs : List R) (accept : Assembly I S D → Bool := fun _ => true) :
    Option (Assembly I S D × List R × Nat) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    (Assignment.repairCounts p.compatible (slots.map p.choices) rule cost required prefs
      (fun bs => accept (plan.joined root bs))).map fun (bs,unmet,total) =>
        (plan.joined root bs,unmet,total)
  else none

theorem repairCounts_spec (required prefs : List R) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, (rule r).accepts bs) ∧ accept (plan.joined root bs)
    let missed := Preference.missed (fun r bs => (rule r).accepts bs) prefs
    match plan.repairCounts root slots rule cost required prefs accept with
    | none => ¬ (valid ∧ plan.CountsFeasible root slots rule required accept)
    | some (parts,unmet,total) =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ unmet = missed bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      total = (unmet.map cost).sum ∧
      ∀ other, fits other → total ≤ ((missed other).map cost).sum := by
  unfold repairCounts
  dsimp only
  by_cases good : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
  case neg =>
    rw [ite_eq_right good]
    exact fun h => good h.1
  rw [ite_eq_left good]
  let p := plan.forRoot root
  have spec := Assignment.repairCounts_spec p.compatible (slots.map p.choices) rule cost
    required prefs (fun bs => accept (plan.joined root bs))
  cases h : Assignment.repairCounts p.compatible (slots.map p.choices) rule cost
      required prefs (fun bs => accept (plan.joined root bs)) <;> rw [h] at spec
  · rintro ⟨_,bs,fit,counts,ok⟩
    exact spec bs ⟨⟨(p.fits_iff ..).mpr fit,ok⟩,counts⟩
  · rename_i result
    obtain ⟨bs,unmet,total⟩ := result
    obtain ⟨⟨⟨valid,ok⟩,counts⟩,miss,eq,best⟩ := spec
    have fit := (p.fits_iff ..).mp valid
    exact ⟨good,plan.joined_valid good.1 good.2 fit,
      by simp [Assembly.resolve,Assembly.findPart,joined],ok,
      ⟨bs,⟨fit,counts,ok⟩,rfl,miss,plan.joined_resolves good.1 good.2 fit⟩,eq,
      fun other f => best other ⟨⟨(p.fits_iff ..).mpr f.1,f.2.2⟩,f.2.1⟩⟩

end Counts

variable (keep : S → Asset I D → Bool) (cost : S → Nat)

/-- The slot names of unmet preferences, in selection order. -/
def missed (bs : List (S × Asset I D)) :=
  (bs.filter fun b => !keep b.1 b.2).map Prod.fst

private def preference (slots : List S) (s : S) : Assignment.Restriction (S × Asset I D) :=
  ⟨slots.idxOf s,fun b => keep s b.2⟩

omit [DecidableEq I] in
private theorem unmet_eq {slots : List S} (unique : slots.Nodup)
    {bs : List (S × Asset I D)} (fit : plan.Fits slots bs) :
    Assignment.unmet (preference keep slots) slots bs = missed keep bs := by
  have keys := fit.1
  subst slots
  unfold Assignment.unmet missed
  rw [List.filter_map]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro b m
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp m
  have pos : (bs.map Prod.fst)[i]? = some b.1 := by rw [List.getElem?_map,hit]; rfl
  obtain ⟨lt,atSlot⟩ := List.getElem?_eq_some_iff.mp pos
  have eq : (bs.map Prod.fst).idxOf b.1 = i := by rw [← atSlot,unique.idxOf_getElem i lt]
  simp [preference,Assignment.Restriction.accepted,eq,hit]

/-- Choose a complete selection with minimum total cost of unmet preferences.
Each slot contributes its cost once if its predicate fails. -/
def prefer (slots : List S) : Option (List (S × Asset I D) × List S × Nat) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    match Assignment.repair plan.compatible (preference keep slots) cost
        (slots.map plan.choices) [] slots with
    | .assigned bs changed total => some (bs,changed,total)
    | _ => none
  else none

theorem prefer_spec (slots : List S) :
    match plan.prefer keep cost slots with
    | none => ¬ ((plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ plan.Feasible slots)
    | some (bs,changed,total) =>
      (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ plan.Fits slots bs ∧
      changed = missed keep bs ∧ total = (changed.map cost).sum ∧
      ∀ ys, plan.Fits slots ys → total ≤ ((missed keep ys).map cost).sum := by
  unfold prefer
  by_cases ok : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
  · rw [ite_eq_left ok]
    have spec := Assignment.repair_sound plan.compatible (preference keep slots) cost
      (slots.map plan.choices) [] slots
    cases h : Assignment.repair plan.compatible (preference keep slots) cost
        (slots.map plan.choices) [] slots <;> rw [h] at spec
    · rename_i bs changed total
      obtain ⟨valid,miss,score,best⟩ := spec
      have fit := (plan.fits_iff ..).mp valid.1
      have eq := plan.unmet_eq keep ok.2 fit
      refine ⟨ok.1,ok.2,fit,miss.trans eq,?_,?_⟩
      · rw [miss]; exact score
      · intro ys feasible
        rw [← plan.unmet_eq keep ok.2 feasible]
        exact best ys ⟨(plan.fits_iff ..).mpr feasible,by simp⟩
    · rename_i s
      have lt := List.idxOf_lt_length_iff.mpr (show s ∈ slots from spec.1)
      have le : slots.length ≤ slots.idxOf s := by
        simpa [preference] using spec.2
      omega
    · rintro ⟨_,_,bs,fit⟩
      exact spec bs ⟨(plan.fits_iff ..).mpr fit,by simp⟩
  · simp only [ok,ite_false]
    exact fun h => ok ⟨h.1,h.2.1⟩

/-- A requirement on one slot or a directed relation between two distinct slots. -/
inductive Requirement (I S D : Type) where
  | atSlot (slot : S) (accepts : Asset I D → Bool)
  | between (source target : S) (accepts : Asset I D → Asset I D → Bool)

def Requirement.valid (slots : List S) : Requirement I S D → Bool
  | .atSlot s _ => slots.contains s
  | .between s t _ => s != t && slots.contains s && slots.contains t

private def Requirement.localTest (s : S) (a : Asset I D) : Requirement I S D → Bool
  | .atSlot t f => s != t || f a
  | .between .. => true

private def Requirement.pairTest (s t : S) (a b : Asset I D) : Requirement I S D → Bool
  | .atSlot .. => true
  | .between x y f => s != x || t != y || f a b

variable (rule : R → Requirement I S D)

/-- Add named requirements to the existing eligibility and relation checks. -/
def constrain (requests : List R) : AssetPlan I S D where
  catalog := plan.catalog
  eligible s a := plan.eligible s a && requests.all fun r => (rule r).localTest s a
  relates s t a b := plan.relates s t a b && requests.all fun r => (rule r).pairTest s t a b

omit [DecidableEq I] in
theorem feasible_sublist {slots : List S} {xs ys : List R} (sub : ys.Sublist xs)
    (ok : (plan.constrain rule xs).Feasible slots) :
    (plan.constrain rule ys).Feasible slots := by
  obtain ⟨bs,order,allowed,pairs⟩ := ok
  refine ⟨bs,order,?_,?_⟩
  · simp only [constrain,Bool.and_eq_true,List.all_eq_true] at allowed ⊢
    exact fun b mem => ⟨(allowed b mem).1,(allowed b mem).2.1,
      fun r h => (allowed b mem).2.2 r (sub.subset h)⟩
  · simp only [constrain,Bool.and_eq_true,List.all_eq_true] at pairs ⊢
    exact pairs.imp fun {a b} h =>
      ⟨⟨h.1.1,fun r m => h.1.2 r (sub.subset m)⟩,⟨h.2.1,fun r m => h.2.2 r (sub.subset m)⟩⟩

inductive Diagnosis (I S D R : Type) where
  | duplicateIds
  | duplicateSlots
  | invalid (request : R)
  | impossible
  | selected (bindings : List (S × Asset I D))
  | conflict (requests : List R)
  deriving Repr

private def attempt (slots : List S) (requests : List R) :=
  let p := plan.constrain rule requests
  Assignment.solve p.compatible (slots.map p.choices)

omit [DecidableEq I] in
private theorem attempt_iff (slots : List S) (requests : List R) :
    (plan.attempt rule slots requests).isSome ↔ (plan.constrain rule requests).Feasible slots := by
  let p := plan.constrain rule requests
  rw [← feasible_iff]
  unfold attempt
  cases h : Assignment.solve p.compatible (slots.map p.choices) with
  | none =>
    have no := (Assignment.solve_none_iff p.compatible _).mp h
    exact iff_of_false (by simp) (fun ⟨bs,ok⟩ => no bs ok)
  | some bs =>
    exact iff_of_true (by simp) ⟨bs,Assignment.solve_valid p.compatible h⟩

/-- Keep every slot and base rule fixed while isolating conflicting requests. -/
def diagnose (slots : List S) (requests : List R) : Diagnosis I S D R :=
  if (plan.catalog.map Asset.id).Nodup then
    if slots.Nodup then
      match requests.find? (fun r => !(rule r).valid slots) with
      | some r => .invalid r
      | none =>
        match plan.attempt rule slots requests with
        | some bs => .selected bs
        | none =>
          let core := Assignment.isolate (fun rs => (plan.attempt rule slots rs).isSome) requests
          if core.isEmpty then .impossible else .conflict core
    else .duplicateSlots
  else .duplicateIds

def DiagnosisSpec (slots : List S) (requests : List R) (result : Diagnosis I S D R) : Prop :=
  let ids := (plan.catalog.map Asset.id).Nodup
  let ready := ids ∧ slots.Nodup ∧ ∀ r ∈ requests, (rule r).valid slots
  match result with
  | .duplicateIds => ¬ ids
  | .duplicateSlots => ids ∧ ¬ slots.Nodup
  | .invalid r => ids ∧ slots.Nodup ∧ r ∈ requests ∧ (rule r).valid slots = false
  | .impossible => ready ∧ ¬ plan.Feasible slots
  | .selected bs => ready ∧ (plan.constrain rule requests).Fits slots bs
  | .conflict core =>
    ready ∧ core.Sublist requests ∧ core ≠ [] ∧
    ¬ (plan.constrain rule requests).Feasible slots ∧
    ¬ (plan.constrain rule core).Feasible slots ∧
    ∀ rs, rs.Sublist core → rs.length < core.length → (plan.constrain rule rs).Feasible slots

omit [DecidableEq I] in
theorem constrain_nil : plan.constrain rule [] = plan := by
  cases plan
  simp [constrain]

theorem diagnose_sound (slots : List S) (requests : List R) :
    plan.DiagnosisSpec rule slots requests (plan.diagnose rule slots requests) := by
  unfold diagnose
  split
  case isFalse => assumption
  rename_i ids
  split
  case isFalse => exact ⟨ids,by assumption⟩
  rename_i unique
  split
  · rename_i hit
    exact ⟨ids,unique,List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩
  rename_i valid
  have ready : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧
      ∀ r ∈ requests, (rule r).valid slots := ⟨ids,unique,by simpa using valid⟩
  split
  · rename_i bs hit
    let p := plan.constrain rule requests
    exact ⟨ready,(p.fits_iff slots bs).mp (Assignment.solve_valid p.compatible hit)⟩
  rename_i fail
  have bad : ¬ (plan.constrain rule requests).Feasible slots := by
    rw [← plan.attempt_iff,fail]
    simp
  have spec := Assignment.isolate_spec _ _ (plan.attempt_iff rule slots)
    (fun sub ok => plan.feasible_sublist rule sub ok) requests bad
  dsimp only at spec ⊢
  generalize eq : Assignment.isolate _ requests = core at spec ⊢
  obtain ⟨sub,still,minimal⟩ := spec
  split
  · rename_i empty
    have nil : core = [] := by simpa using empty
    rw [nil,constrain_nil] at still
    exact ⟨ready,still⟩
  · exact ⟨ready,sub,by simpa using ‹¬ core.isEmpty = true›,bad,still,minimal⟩

/-- Evaluate a requirement on the supplied slots. Validate slot names before calling. -/
def Requirement.met (r : Requirement I S D) (bs : List (S × Asset I D)) : Bool :=
  (bs.all fun b => r.localTest b.1 b.2) &&
    decide (bs.Pairwise fun a b =>
      r.pairTest a.1 b.1 a.2 b.2 ∧ r.pairTest b.1 a.1 b.2 a.2)

omit [DecidableEq I] in
theorem fits_constrain (slots : List S) (rs : List R) (bs : List (S × Asset I D)) :
    (plan.constrain rule rs).Fits slots bs ↔
      plan.Fits slots bs ∧ ∀ r ∈ rs, (rule r).met bs := by
  simp only [Fits,constrain,Requirement.met,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.pairwise_iff_getElem]
  grind

omit [DecidableEq I] in
private theorem attempt_spec (slots : List S) :
    Preference.SolverSpec (plan.attempt rule slots) (fun r bs => (rule r).met bs)
      (plan.Fits slots) := by
  intro rs
  cases h : plan.attempt rule slots rs with
  | none =>
    intro bs ok
    have feasible := (plan.attempt_iff rule slots rs).mpr ⟨bs,(plan.fits_constrain ..).mpr ok⟩
    simp [h] at feasible
  | some bs =>
    let p := plan.constrain rule rs
    exact (plan.fits_constrain ..).mp ((p.fits_iff slots bs).mp
      (Assignment.solve_valid p.compatible h))

variable (cost : R → Nat)

/-- Minimize the penalty for unmet local and directed requirements. Invalid names,
duplicate identifiers and infeasible hard requirements return no selection. -/
def repair (slots : List S) (required prefs : List R) :
    Option (List (S × Asset I D) × List R × Nat) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧
      (required ++ prefs).all (fun r => (rule r).valid slots) then
    (Preference.minimize (plan.attempt rule slots) cost required prefs).map fun (bs,total) =>
      (bs,Preference.missed (fun r xs => (rule r).met xs) prefs bs,total)
  else none

theorem repair_spec (slots : List S) (required prefs : List R) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧
      ∀ r ∈ required ++ prefs, (rule r).valid slots
    let hard := plan.constrain rule required
    let missed := Preference.missed (fun r xs => (rule r).met xs) prefs
    match plan.repair rule cost slots required prefs with
    | none => ¬ (valid ∧ hard.Feasible slots)
    | some (bs,unmet,total) =>
      valid ∧ hard.Fits slots bs ∧ unmet = missed bs ∧ total = (unmet.map cost).sum ∧
      ∀ other, hard.Fits slots other → total ≤ ((missed other).map cost).sum := by
  unfold repair
  by_cases good : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧
    (required ++ prefs).all (fun r => (rule r).valid slots)
  · rw [ite_eq_left good]
    rw [List.all_eq_true] at good
    have spec := Preference.minimize_spec _ _ cost _ (plan.attempt_spec rule slots) required prefs
    cases h : Preference.minimize (plan.attempt rule slots) cost required prefs <;> rw [h] at spec
    · exact fun ⟨_,bs,fit⟩ =>
        spec bs ((plan.fits_constrain ..).mp fit)
    · rename_i result
      obtain ⟨bs,total⟩ := result
      obtain ⟨ok,eq,best⟩ := spec
      exact ⟨good,(plan.fits_constrain ..).mpr ok,rfl,eq,
        fun other fit => best other ((plan.fits_constrain ..).mp fit)⟩
  · rw [ite_eq_right good]
    rw [List.all_eq_true] at good
    exact fun h => good h.1

section Impact
variable (root : Asset I D) (slots : List S)
    (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D))
    (requests : List R) (accept : Assembly I S D → Bool)

/-- Compare the minimum assembly cost before and after applying slot and
pair requirements. Invalid identifiers or requests give none. -/
def requestCost (accept : Assembly I S D → Bool := fun _ => true) :
    Option (Assignment.CostImpact (S × Asset I D) R) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧
      requests.all (fun r => (rule r).valid slots) then
    some (Assignment.compareWithin (fun caps price rs =>
      let p := (plan.forRoot root).constrain rule rs
      Assignment.minimizeWithin p.compatible (slots.map p.choices) required caps price
        (fun bs => accept (plan.joined root bs))) limits objective requests)
  else none

theorem requestCost_spec :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ ∀ r ∈ requests, (rule r).valid slots
    let fits := fun rs bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ rs, (rule r).met bs) ∧ (∀ r ∈ required, r.accepts bs) ∧
      (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧ accept (plan.joined root bs)
    match plan.requestCost rule root slots required limits objective requests accept with
    | none => ¬ valid
    | some result => valid ∧ Assignment.CostImpact.Spec fits objective.score requests result := by
  intro valid fits
  unfold requestCost
  simp only [List.all_eq_true]
  by_cases ready : valid
  case neg => rw [ite_eq_right ready]; exact ready
  rw [ite_eq_left ready]
  let constrained := fun (caps : List (Assignment.Limit (S × Asset I D))) (rs : List R) bs =>
    (plan.forRoot root).Fits slots bs ∧ (∀ r ∈ rs, (rule r).met bs) ∧
    (∀ r ∈ required, r.accepts bs) ∧ (∀ b ∈ caps, b.measure.score bs ≤ b.maximum) ∧
    accept (plan.joined root bs)
  refine ⟨ready,Assignment.compareWithin_spec _ limits objective constrained ?_ ?_ ?_ _⟩
  · intro limits objective rs
    dsimp only [constrained]
    let p := (plan.forRoot root).constrain rule rs
    have spec := Assignment.minimizeWithin_spec p.compatible (slots.map p.choices) required limits
      objective (fun bs => accept (plan.joined root bs))
    cases h : Assignment.minimizeWithin p.compatible (slots.map p.choices) required limits
        objective (fun bs => accept (plan.joined root bs)) with
    | none =>
      rw [h] at spec
      simpa only [p,fits_iff,fits_constrain,and_assoc] using spec
    | some pair =>
      obtain ⟨xs,n⟩ := pair
      rw [h] at spec
      simpa only [p,fits_iff,fits_constrain,and_assoc] using spec
  · intros; simp only [constrained,List.forall_mem_cons]; grind
  · exact fun sub h => ⟨h.1,fun r mem => h.2.1 r (sub.subset mem),h.2.2⟩

end Impact

end AssetPlan
end Gamelib
