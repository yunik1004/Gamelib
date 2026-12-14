import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Representation
import Gamelib.Verification.Assignment.Constraints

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

/-- Candidate bindings for one row of the assignment problem. -/
def choices (slot : S) := (plan.candidates slot).map (slot,·)

/-- Check both directed relations for a pair of bindings. -/
def compatible (a b : S × Asset I D) : Bool :=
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

theorem fits_iff (slots : List S) (bindings : List (S × Asset I D)) :
    Assignment.Valid plan.compatible (slots.map plan.choices) bindings ↔
      plan.Fits slots bindings := by
  simp only [Assignment.Valid,picks_iff,Fits,compatible,Bool.and_eq_true,and_assoc]

theorem feasible_iff (slots : List S) :
    Assignment.Feasible plan.compatible plan.choices slots ↔ plan.Feasible slots := by
  simp only [Assignment.Feasible,Feasible,fits_iff]

variable [DecidableEq I] [DecidableEq S]

/-- Check whether all slots admit a simultaneous assignment without computing
a conflict core. Duplicate catalog IDs or duplicate slots fail the check. -/
def canAssign (slots : List S) : Bool :=
  decide (plan.catalog.map Asset.id).Nodup && decide slots.Nodup &&
    (Assignment.solve plan.compatible (slots.map plan.choices)).isSome

theorem canAssign_iff (slots : List S) :
    plan.canAssign slots ↔
      (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ plan.Feasible slots := by
  simp only [canAssign,Bool.and_eq_true,decide_eq_true_eq,and_assoc,← feasible_iff]
  cases h : Assignment.solve plan.compatible (slots.map plan.choices) with
  | none =>
    have no : ¬ Assignment.Feasible plan.compatible plan.choices slots := by
      rintro ⟨xs,valid⟩
      exact (Assignment.solve_none_iff ..).mp h xs valid
    simp [no]
  | some xs =>
    have yes : Assignment.Feasible plan.compatible plan.choices slots :=
      ⟨xs,Assignment.solve_valid _ h⟩
    simp [yes]

theorem canAssign_sublist {xs ys : List S} (sub : xs.Sublist ys) (ok : plan.canAssign ys) :
    plan.canAssign xs := by
  obtain ⟨ids,unique,bs,fit⟩ := (plan.canAssign_iff ys).mp ok
  obtain ⟨small,_,valid⟩ := Assignment.valid_sublist plan.compatible
    ((plan.fits_iff ..).mpr fit) (sub.map plan.choices)
  exact (plan.canAssign_iff xs).mpr ⟨ids,unique.sublist sub,small,(plan.fits_iff ..).mp valid⟩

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

/-- Construct the root and leaves from supplied bindings without validating them. -/
def joined (root : Asset I D) (bs : List (S × Asset I D)) : Assembly I S D :=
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

theorem joined_valid {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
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

theorem joined_resolves {root : Asset I D} {slots : List S} {bs : List (S × Asset I D)}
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

end AssetPlan
end Gamelib
