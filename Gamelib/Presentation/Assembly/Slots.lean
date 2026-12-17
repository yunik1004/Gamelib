import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Assembly.Slot

/-! Compare optional attachments to values derived from game state. -/

namespace Gamelib

/-- Require an empty final slot or an attached asset with a specific projected value. -/
structure SlotExpectation (I S K : Type) where
  parent : MountPath I S
  slot : S
  expected : Option K
  deriving DecidableEq, Repr

/-- The index counts expectations from zero, including successful checks. -/
inductive SlotIssue (I S K : Type) where
  | broken (index : Nat) (failure : PathFailure I S)
  | mismatch (index : Nat) (expected actual : Option K)
  deriving DecidableEq, Repr

/-- Zero-based position in the slot requirements for the reported state. -/
def SlotIssue.index {I K T : Type} : SlotIssue I K T → Nat
  | .broken i _ | .mismatch i _ _ => i

namespace Assembly

section Checks
variable {I S D K : Type} [DecidableEq K] (parts : Assembly I S D) (idx : Index I S D)
  (project : Asset I D → K) (requirements : List (SlotExpectation I S K))

private def Index.slotIssue? (r : SlotExpectation I S K) (i : Nat) : Option (SlotIssue I S K) :=
  match idx.readSlot r.parent r.slot with
  | .error e => some (.broken i e)
  | .ok asset =>
    let actual := asset.map project
    if r.expected = actual then none else some (.mismatch i r.expected actual)

/-- Check each expectation independently. Preserve duplicates and input order. -/
def Index.slotIssues :=
  requirements.zipIdx.filterMap fun (r,i) => idx.slotIssue? project r i

/-- Stop at the first mismatch or failed lookup. -/
def Index.firstSlotIssue? :=
  findSomeIndexed? (fun _ => true) (idx.slotIssue? project) 0 requirements

theorem Index.firstSlotIssue?_eq :
    idx.firstSlotIssue? project requirements = (idx.slotIssues project requirements).head? :=
  findSomeIndexed?_all _ _ _

variable [DecidableEq I] [DecidableEq S]

/-- Check the named slots using first-match lookup. Run the structural audit
separately to catch duplicate declarations, cycles and unrelated broken links. -/
def slotIssues := parts.linearIndex.slotIssues project requirements

/-- Return the first failed expectation without building the full report. -/
def firstSlotIssue? := parts.linearIndex.firstSlotIssue? project requirements

theorem firstSlotIssue?_eq :
    parts.firstSlotIssue? project requirements = (parts.slotIssues project requirements).head? :=
  parts.linearIndex.firstSlotIssue?_eq project requirements

@[simp] theorem index_slotIssues [Hashable I] [Hashable S] :
    parts.index.slotIssues project requirements = parts.slotIssues project requirements := by
  rw [index_eq_linearIndex]; rfl

@[simp] theorem index_firstSlotIssue? [Hashable I] [Hashable S] :
    parts.index.firstSlotIssue? project requirements = parts.firstSlotIssue? project requirements := by
  rw [index_eq_linearIndex]; rfl

theorem broken_mem_slotIssues (i : Nat) (e : PathFailure I S) :
    .broken i e ∈ parts.slotIssues project requirements ↔
      ∃ r, requirements[i]? = some r ∧ parts.readSlot r.parent r.slot = .error e := by
  simp only [slotIssues,Index.slotIssues,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  apply exists_congr
  intro r
  unfold Index.slotIssue? readSlot
  cases parts.linearIndex.readSlot r.parent r.slot <;> simp
  all_goals grind

theorem mismatch_mem_slotIssues (i : Nat) (expected actual : Option K) :
    .mismatch i expected actual ∈ parts.slotIssues project requirements ↔
      ∃ r asset, requirements[i]? = some r ∧ parts.readSlot r.parent r.slot = .ok asset ∧
        r.expected = expected ∧ asset.map project = actual ∧ expected ≠ actual := by
  simp only [slotIssues,Index.slotIssues,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  apply exists_congr
  intro r
  unfold Index.slotIssue? readSlot
  cases parts.linearIndex.readSlot r.parent r.slot <;> simp
  all_goals grind

theorem slotIssues_eq_nil_iff :
    parts.slotIssues project requirements = [] ↔
      ∀ r ∈ requirements, ∃ asset, parts.readSlot r.parent r.slot = .ok asset ∧
        asset.map project = r.expected := by
  have ok (r : SlotExpectation I S K) (i : Nat) :
      parts.linearIndex.slotIssue? project r i = none ↔
        ∃ asset, parts.readSlot r.parent r.slot = .ok asset ∧ asset.map project = r.expected := by
    unfold Index.slotIssue? readSlot
    cases parts.linearIndex.readSlot r.parent r.slot <;> simp [eq_comm]
  simp only [slotIssues,Index.slotIssues,List.filterMap_eq_nil_iff,Prod.forall,ok]
  constructor
  · intro h r mem
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
    exact h r i (List.mem_zipIdx_iff_getElem?.mpr atIndex)
  · intro h r i mem
    exact h r (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))

theorem firstSlotIssue?_eq_none_iff :
    parts.firstSlotIssue? project requirements = none ↔
      ∀ r ∈ requirements, ∃ asset, parts.readSlot r.parent r.slot = .ok asset ∧
        asset.map project = r.expected := by
  rw [firstSlotIssue?_eq,List.head?_eq_none_iff,slotIssues_eq_nil_iff]

end Checks

section Prepared
variable {I K D T : Type} [DecidableEq T] (idx : Index I K D)
  (project : Asset I D → T) (requirements : List (SlotExpectation I K T))

/-- Check a prepared assembly and keep the first failed requirement with its
diagnostic. Stop at the first mismatch or broken path. -/
def Index.firstSlotFailure? : Option (SlotExpectation I K T × SlotIssue I K T) :=
  findSomeIndexed? (fun _ => true)
    (fun r i => (idx.slotIssue? project r i).map (r,·)) 0 requirements

theorem Index.firstSlotFailure?_map :
    (idx.firstSlotFailure? project requirements).map Prod.snd =
      idx.firstSlotIssue? project requirements := by
  simp only [Index.firstSlotIssue?,Index.firstSlotFailure?,findSomeIndexed?_all,← List.head?_map,
    List.map_filterMap,Option.map_map,Function.comp_def,Option.map_id']

theorem Index.firstSlotFailure?_eq :
    idx.firstSlotFailure? project requirements = (do
      let issue ← idx.firstSlotIssue? project requirements
      let req ← requirements[issue.index]?
      return (req,issue)) := by
  rw [← Index.firstSlotFailure?_map]
  cases h : idx.firstSlotFailure? project requirements with
  | none => rfl
  | some result =>
    obtain ⟨req,issue⟩ := result
    rw [Index.firstSlotFailure?,findSomeIndexed?_all] at h
    obtain ⟨⟨r,i⟩,mem,hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
    rw [List.mem_zipIdx_iff_getElem?] at mem
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at hit
    obtain ⟨problem,eq,rfl,rfl⟩ := hit
    have pos : problem.index = i := by
      simp only [Index.slotIssue?] at eq
      split at eq
      · cases eq; rfl
      · split at eq <;> cases eq; rfl
    simp only at mem
    simp [pos,mem]

end Prepared

section Snapshot
variable {I K D T : Type} [DecidableEq I] [DecidableEq K] [DecidableEq T]
  (parts : Assembly I K D) (project : Asset I D → T) (requirements : List (SlotExpectation I K T))

/-- Return the first failing slot with its parent path and expected value, including
when a broken path prevents reading the slot. Uses first-match lookup. -/
def firstSlotFailure? : Option (SlotExpectation I K T × SlotIssue I K T) := do
  let issue ← parts.firstSlotIssue? project requirements
  let req ← requirements[issue.index]?
  return (req,issue)

private def firstSlotFailureFast := parts.linearIndex.firstSlotFailure? project requirements

@[csimp] private theorem firstSlotFailure_fast_eq :
    @firstSlotFailure? = @firstSlotFailureFast := by
  funext I K D T _ _ _ parts project requirements
  exact (parts.linearIndex.firstSlotFailure?_eq project requirements).symm

@[simp] theorem index_firstSlotFailure? [Hashable I] [Hashable K] :
    parts.index.firstSlotFailure? project requirements =
      parts.firstSlotFailure? project requirements := by
  rw [index_eq_linearIndex,Index.firstSlotFailure?_eq]; rfl

theorem firstSlotFailure?_eq_some {req : SlotExpectation I K T} {issue : SlotIssue I K T} :
    parts.firstSlotFailure? project requirements = some (req,issue) ↔
      parts.firstSlotIssue? project requirements = some issue ∧ requirements[issue.index]? = some req := by
  simp [firstSlotFailure?,Option.bind_eq_some_iff]
  grind

theorem firstSlotFailure?_isSome :
    (parts.firstSlotFailure? project requirements).isSome =
      (parts.firstSlotIssue? project requirements).isSome := by
  rw [firstSlotFailure_fast_eq,firstSlotFailureFast,firstSlotIssue?,
    ← Index.firstSlotFailure?_map,Option.isSome_map]

/-- A broken path reproduces the reported lookup error. A mismatch reproduces
both the expected and actual projected values from the named slot. -/
theorem firstSlotFailure?_read {req : SlotExpectation I K T} {issue : SlotIssue I K T}
    (hit : parts.firstSlotFailure? project requirements = some (req,issue)) :
    match issue with
    | .broken _ e => parts.readSlot req.parent req.slot = .error e
    | .mismatch _ expected actual =>
      ∃ asset, parts.readSlot req.parent req.slot = .ok asset ∧
        req.expected = expected ∧ asset.map project = actual ∧ expected ≠ actual := by
  obtain ⟨first,atIndex⟩ := (parts.firstSlotFailure?_eq_some project requirements).mp hit
  rw [firstSlotIssue?_eq] at first
  have mem := List.mem_of_mem_head? first
  cases issue with
  | broken i e =>
    obtain ⟨r,found,why⟩ := (parts.broken_mem_slotIssues project requirements i e).mp mem
    have := Option.some.inj (found.symm.trans atIndex)
    subst r
    exact why
  | mismatch i x y =>
    obtain ⟨r,asset,found,why⟩ := (parts.mismatch_mem_slotIssues project requirements i x y).mp mem
    have := Option.some.inj (found.symm.trans atIndex)
    subst r
    exact ⟨asset,why⟩

end Snapshot

end Assembly
end Gamelib
