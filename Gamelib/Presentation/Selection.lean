import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Representation
import Gamelib.Verification.Assignment
import Gamelib.Verification.Repair

namespace Gamelib

/-- Slot requirements and directed relations over a finite asset catalog. -/
structure AssetPlan (I S D : Type) where
  catalog : List (Asset I D)
  eligible : S → Asset I D → Bool
  relates : S → S → Asset I D → Asset I D → Bool := fun _ _ _ _ => true

namespace AssetPlan
variable {I S D R P : Type}

/-- Use the same rule predicates for candidate selection and mounted asset checks. -/
def ofRules (catalog : List (Asset I D)) (test : R → Asset I D → Bool)
    (compareAssets : P → Asset I D → Asset I D → Bool)
    (rules : S → List R) (relations : S → S → List P) : AssetPlan I S D where
  catalog := catalog
  eligible s a := (rules s).all fun r => test r a
  relates s t a b := (relations s t).all fun r => compareAssets r a b

inductive Result (I S D : Type) where
  | duplicateIds
  | duplicateSlots
  | selected (bindings : List (S × Asset I D))
  | conflict (slots : List S)
  deriving Repr

variable (plan : AssetPlan I S D)

def candidates (slot : S) : List (Asset I D) :=
  plan.catalog.filter (plan.eligible slot)

private def choices (slot : S) := (plan.candidates slot).map (slot,·)

private def compatible (a b : S × Asset I D) : Bool :=
  plan.relates a.1 b.1 a.2 b.2 && plan.relates b.1 a.1 b.2 a.2

def Fits (slots : List S) (bindings : List (S × Asset I D)) : Prop :=
  bindings.map Prod.fst = slots ∧
  (∀ b ∈ bindings, b.2 ∈ plan.catalog ∧ plan.eligible b.1 b.2) ∧
  bindings.Pairwise (fun a b =>
    plan.relates a.1 b.1 a.2 b.2 ∧ plan.relates b.1 a.1 b.2 a.2)

def Feasible (slots : List S) := ∃ bindings, plan.Fits slots bindings

private theorem picks_iff (slots : List S) (bindings : List (S × Asset I D)) :
    Assignment.Picks (slots.map plan.choices) bindings ↔
      bindings.map Prod.fst = slots ∧
      ∀ b ∈ bindings, b.2 ∈ plan.catalog ∧ plan.eligible b.1 b.2 := by
  induction slots generalizing bindings with
  | nil => cases bindings <;> simp [Assignment.Picks]
  | cons s slots ih =>
    cases bindings with
    | nil => simp [Assignment.Picks]
    | cons b bs =>
      obtain ⟨t,a⟩ := b
      simp [Assignment.Picks,choices,candidates,ih]
      grind

private theorem fits_iff (slots : List S) (bindings : List (S × Asset I D)) :
    Assignment.Valid plan.compatible (slots.map plan.choices) bindings ↔
      plan.Fits slots bindings := by
  simp only [Assignment.Valid,picks_iff,Fits,compatible,Bool.and_eq_true,and_assoc]

private theorem feasible_iff (slots : List S) :
    Assignment.Feasible plan.compatible plan.choices slots ↔ plan.Feasible slots := by
  simp only [Assignment.Feasible,Feasible,fits_iff]

variable [DecidableEq I] [DecidableEq S]

/-- Check identifiers before searching. An asset may fill multiple slots unless
a relation forbids sharing. Compare distinct slots in both directions. -/
def select (slots : List S) : Result I S D :=
  if (plan.catalog.map Asset.id).Nodup then
    if slots.Nodup then
      match Assignment.solveOrConflict plan.compatible plan.choices slots with
      | .ok bindings => .selected bindings
      | .error core => .conflict core
    else .duplicateSlots
  else .duplicateIds

def Spec (slots : List S) : Result I S D → Prop
  | .duplicateIds => ¬ (plan.catalog.map Asset.id).Nodup
  | .duplicateSlots => (plan.catalog.map Asset.id).Nodup ∧ ¬ slots.Nodup
  | .selected bindings =>
    (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ plan.Fits slots bindings
  | .conflict core =>
    (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ ¬ plan.Feasible slots ∧
    core.Sublist slots ∧ ¬ plan.Feasible core ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → plan.Feasible ys

theorem select_sound (slots : List S) : plan.Spec slots (plan.select slots) := by
  unfold select
  split
  · rename_i ids
    split
    · rename_i unique
      have h := Assignment.solveOrConflict_spec plan.compatible plan.choices slots
      cases hit : Assignment.solveOrConflict plan.compatible plan.choices slots with
      | ok bs =>
        rw [hit] at h
        exact ⟨ids,unique,(plan.fits_iff slots bs).mp h⟩
      | error core =>
        rw [hit] at h
        simp only [feasible_iff] at h
        refine ⟨ids,unique,?_,h⟩
        rintro ⟨bs,fit⟩
        obtain ⟨xs,_,ok⟩ := Assignment.valid_sublist plan.compatible
          ((plan.fits_iff ..).mpr fit) (h.1.map plan.choices)
        exact h.2.1 ⟨xs,(plan.fits_iff ..).mp ok⟩
    · exact ⟨ids,‹_›⟩
  · exact ‹¬ (plan.catalog.map Asset.id).Nodup›

/-- Return the IDs that can fill a slot in a complete selection. Missing slots
and duplicate identifiers give none. An infeasible selection gives some []. -/
def viableIds (slots : List S) (slot : S) : Option (List I) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ slot ∈ slots then
    some (Assignment.support plan.compatible (fun b => b.2.id) (slots.map plan.choices)
      (slots.idxOf slot))
  else none

theorem viableIds_defined (slots : List S) (slot : S) :
    (plan.viableIds slots slot).isSome ↔
      (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ slot ∈ slots := by
  unfold viableIds
  split <;> simp_all

private theorem index_iff {slots : List S} (unique : slots.Nodup) {slot : S}
    (mem : slot ∈ slots) (i : Nat) : slots[i]? = some slot ↔ slots.idxOf slot = i := by
  have index {j : Nat} (h : slots[j]? = some slot) : slots.idxOf slot = j := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
    rw [← eq,unique.idxOf_getElem j lt]
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨index,fun eq => by rw [← eq,index hit,hit]⟩

theorem viableIds_iff {slots : List S} {slot : S} {ids : List I}
    (h : plan.viableIds slots slot = some ids) (i : I) :
    i ∈ ids ↔ ∃ bs, plan.Fits slots bs ∧ ∃ a, (slot,a) ∈ bs ∧ a.id = i := by
  unfold viableIds at h
  split at h
  · rename_i valid
    obtain ⟨_,unique,mem⟩ := valid
    cases h
    rw [Assignment.mem_support]
    simp only [fits_iff,List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨bs,fit,⟨s,a⟩,hit,eq⟩
      have same := (index_iff unique mem _).mpr rfl
      rw [← fit.1,List.getElem?_map,fit.1,hit] at same
      have : s = slot := Option.some.inj same
      subst s
      exact ⟨bs,fit,a,List.mem_iff_getElem?.mpr ⟨_,hit⟩,eq⟩
    · rintro ⟨bs,fit,a,m,eq⟩
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp m
      have same : slots[j]? = some slot := by rw [← fit.1,List.getElem?_map,hit]; rfl
      exact ⟨bs,fit,(slot,a),by rw [(index_iff unique mem j).mp same,hit],eq⟩
  · contradiction

/-- Reserve the root ID before searching so a self-reference cannot displace
a usable alternative. Retain the full catalog for duplicate checks. -/
def forRoot (root : Asset I D) : AssetPlan I S D :=
  { plan with eligible := fun s a => a.id != root.id && plan.eligible s a }

private def leaves (bs : List (S × Asset I D)) :=
  plan.catalog.filter fun a => bs.any fun b => b.2.id == a.id

private def joined (root : Asset I D) (bs : List (S × Asset I D)) : Assembly I S D :=
  ⟨root,bs.map fun b => ⟨b.1,b.2.id⟩⟩ :: (plan.leaves bs).map fun a => ⟨a,[]⟩

/-- Build a root with one direct attachment per slot and one leaf per used ID. -/
def assemble (root : Asset I D) (slots : List S) : Option (Assembly I S D) :=
  match (plan.forRoot root).select slots with
  | .selected bs => some (plan.joined root bs)
  | _ => none

omit [DecidableEq S] in
private theorem leaf_mem {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
    (fit : (plan.forRoot root).Fits slots bs) (b) (mem : b ∈ bs) :
    b.2 ∈ plan.leaves bs :=
  List.mem_filter.mpr ⟨(fit.2.1 b mem).1,List.any_eq_true.mpr ⟨b,mem,by simp⟩⟩

omit [DecidableEq S] in
private theorem fresh {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
    (fit : (plan.forRoot root).Fits slots bs) (b) (mem : b ∈ bs) : b.2.id ≠ root.id := by
  have h := (fit.2.1 b mem).2
  simp [forRoot] at h
  exact h.1

omit [DecidableEq S] in
private theorem joined_unique {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
    (ids : (plan.catalog.map Asset.id).Nodup) (fit : (plan.forRoot root).Fits slots bs) :
    ((plan.joined root bs).map (·.asset.id)).Nodup := by
  simp only [joined,List.map_cons,List.map_map,Function.comp_def,List.nodup_cons]
  refine ⟨?_,ids.sublist (List.Sublist.map Asset.id (List.filter_sublist))⟩
  intro h
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp h
  obtain ⟨b,m,hit⟩ := List.any_eq_true.mp (List.mem_filter.mp mem).2
  exact plan.fresh fit b m ((beq_iff_eq.mp hit).trans eq)

private theorem joined_valid {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
    (ids : (plan.catalog.map Asset.id).Nodup) (unique : slots.Nodup)
    (fit : (plan.forRoot root).Fits slots bs) :
    (plan.joined root bs).issues = [] := by
  apply Assembly.issues_eq_nil_of_rank _ (fun i => if i = root.id then 1 else 0)
    (plan.joined_unique ids fit)
  · simp [joined,Function.comp_def,fit.1,unique]
  · simp only [joined,List.forall_mem_cons,List.forall_mem_map,List.not_mem_nil,
      false_implies,implies_true,and_true,List.map_cons,List.map_map,Function.comp_def]
    intro b m
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Asset.id) (plan.leaf_mem fit b m))
  · intro p _
    simp only [joined,List.length_cons]
    split <;> omega
  · simp only [joined,List.forall_mem_cons,List.forall_mem_map,List.not_mem_nil,
      false_implies,implies_true,and_true]
    intro b m
    simp [plan.fresh fit b m]

theorem find_unique {A K : Type} [DecidableEq K] (key : A → K)
    {xs : List A} (unique : (xs.map key).Nodup) {x : A} (mem : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | m
    · simp
    · have ne : key y ≠ key x := fun eq =>
        unique.1 (eq ▸ List.mem_map_of_mem (f := key) m)
      simp [ne,ih unique.2 m]

private theorem joined_resolves {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
    (ids : (plan.catalog.map Asset.id).Nodup) (unique : slots.Nodup)
    (fit : (plan.forRoot root).Fits slots bs) (b) (mem : b ∈ bs) :
    (plan.joined root bs).resolve root.id [b.1] = some b.2 := by
  let mounts := bs.map fun b => (⟨b.1,b.2.id⟩ : Mount S I)
  have first : (plan.joined root bs).findPart root.id = some ⟨root,mounts⟩ := by
    simp [Assembly.findPart,joined,mounts]
  have slotsOk : (mounts.map Mount.slot).Nodup := by
    simpa [mounts,Function.comp_def,fit.1] using unique
  have link : (⟨b.1,b.2.id⟩ : Mount S I) ∈ mounts := List.mem_map_of_mem mem
  have mounted := find_unique Mount.slot slotsOk link
  have step : (plan.joined root bs).child root.id b.1 = some b.2.id := by
    simp [Assembly.child,first,mounted]
  have leaf : (⟨b.2,[]⟩ : Part I S D) ∈ plan.joined root bs :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (plan.leaf_mem fit b mem))
  have found : (plan.joined root bs).findPart b.2.id = some ⟨b.2,[]⟩ :=
    find_unique (fun p : Part I S D => p.asset.id) (plan.joined_unique ids fit) leaf
  simp [Assembly.resolve,step,found]

theorem assemble_valid {root : Asset I D} {slots : List S} {parts : Assembly I S D}
    (hit : plan.assemble root slots = some parts) :
    parts.issues = [] ∧ parts.resolve root.id [] = some root ∧
    ∃ bs, (plan.forRoot root).select slots = .selected bs ∧ plan.Fits slots bs ∧
      ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2 := by
  unfold assemble at hit
  split at hit <;> try contradiction
  rename_i bs selected
  cases hit
  have ok := (plan.forRoot root).select_sound slots
  rw [selected] at ok
  obtain ⟨ids,unique,fit⟩ := ok
  refine ⟨plan.joined_valid ids unique fit,?_,bs,selected,?_,plan.joined_resolves ids unique fit⟩
  · simp [Assembly.resolve,Assembly.findPart,joined]
  · refine ⟨fit.1,fun b m => ?_,fit.2.2⟩
    have h := fit.2.1 b m
    simp [forRoot] at h
    exact ⟨h.1,h.2.2⟩

theorem assemble_iff (root : Asset I D) (slots : List S) :
    (plan.assemble root slots).isSome ↔
      (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ (plan.forRoot root).Feasible slots := by
  have ok := (plan.forRoot root).select_sound slots
  unfold assemble
  cases h : (plan.forRoot root).select slots <;> rw [h] at ok
  · exact iff_of_false (by simp) (fun x => ok x.1)
  · exact iff_of_false (by simp) (fun x => ok.2 x.2.1)
  · exact iff_of_true rfl ⟨ok.1,ok.2.1,_,ok.2.2⟩
  · exact iff_of_false (by simp) (fun x => ok.2.2.1 x.2.2)

/-- The assembly contains the root and exactly the selected IDs, each once.
No unrequested slot has a child. -/
theorem assemble_exact {root : Asset I D} {slots : List S} {parts : Assembly I S D}
    {bs : List (S × Asset I D)} (hit : plan.assemble root slots = some parts)
    (selected : (plan.forRoot root).select slots = .selected bs) :
    (parts.map (·.asset.id)).Nodup ∧
    (∀ i, i ∈ parts.map (·.asset.id) ↔ i = root.id ∨ ∃ b ∈ bs, b.2.id = i) ∧
    (∀ s, parts.child root.id s = none ↔ s ∉ slots) := by
  have ok := (plan.forRoot root).select_sound slots
  rw [selected] at ok
  obtain ⟨ids,_,fit⟩ := ok
  simp [assemble,selected] at hit
  subst parts
  refine ⟨plan.joined_unique ids fit,?_,?_⟩
  · intro i
    simp only [joined,List.map_cons,List.mem_cons,List.map_map,Function.comp_def]
    apply or_congr_right
    constructor
    · rintro mem
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
      simpa using (List.mem_filter.mp m).2
    · rintro ⟨b,m,rfl⟩
      exact List.mem_map_of_mem (f := Asset.id) (plan.leaf_mem fit b m)
  · intro s
    have eq : ((plan.joined root bs).child root.id s) =
        ((bs.map fun b => (⟨b.1,b.2.id⟩ : Mount S I)).find? (fun m => m.slot == s)).map Mount.child := by
      simp [Assembly.child,Assembly.findPart,joined,Option.bind_eq_bind]
      cases bs.find? ((fun m : Mount S I => m.slot == s) ∘ fun b => ⟨b.1,b.2.id⟩) <;> rfl
    rw [eq,Option.map_eq_none_iff,List.find?_eq_none,← fit.1]
    simp only [List.forall_mem_map]
    simp [List.mem_map]
    grind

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
  have eq := (index_iff unique (List.mem_map_of_mem m) i).mp pos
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

end AssetPlan
end Gamelib
