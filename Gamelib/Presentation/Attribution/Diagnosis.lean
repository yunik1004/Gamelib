import Gamelib.Presentation.Attribution.Adjustment
import Gamelib.Verification.Assignment.Basic

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private def testOffsets (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (indices : List Nat) :=
  ((plan.matching trace).solvePairs
    (offsetCheck trace (indices.filterMap (offsets[·]?)))).isSome

private theorem testOffsets_iff (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (indices : List Nat) :
    plan.testOffsets trace offsets indices ↔
      plan.CanSync trace (indices.filterMap (offsets[·]?)) := by
  exact (plan.matching trace).solvePairs_iff _

private theorem allOffsets (offsets : List Offset) :
    (List.range offsets.length).filterMap (offsets[·]?) = offsets := by
  induction offsets with
  | nil => rfl
  | cons o os ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,
      List.getElem?_cons_zero,List.filterMap_map,Function.comp_def,List.getElem?_cons_succ,ih]

inductive SyncDiagnosis (I : Type) where
  | issues (errors : List (CueIssue I))
  | invalidOffset (index : Nat)
  | assigned (owners : List Nat)
  | shortage (rules : List Nat)
  | overload (rules : List Nat)
  | unassignable
  | conflict (offsetIndices : List Nat)
  deriving Repr, DecidableEq

/-- Explain failed synchronization without relaxing cue counts or removing any recording. -/
def explainSync (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    SyncDiagnosis I :=
  match plan.synchronize through trace offsets with
  | .issues errors => .issues errors
  | .invalidOffset i => .invalidOffset i
  | .assigned owners => .assigned owners
  | .impossible =>
    match (plan.matching trace).solve with
    | .shortage rules => .shortage rules
    | .overload rules => .overload rules
    | _ =>
      let core := Assignment.isolate (plan.testOffsets trace offsets) (List.range offsets.length)
      if core.isEmpty then .unassignable else .conflict core

def ExplanationSpec (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (result : SyncDiagnosis I) : Prop :=
  let verdict := plan.synchronize through trace offsets
  let m := plan.matching trace
  match result with
  | .issues errors => verdict = .issues errors
  | .invalidOffset i => verdict = .invalidOffset i
  | .assigned owners => verdict = .assigned owners
  | .shortage rules => verdict = .impossible ∧ m.shortage rules
  | .overload rules => verdict = .impossible ∧ m.overload rules
  | .unassignable => verdict = .impossible ∧ ¬ ∃ owners, m.accepts owners
  | .conflict core =>
    let works := fun indices : List Nat => plan.CanSync trace (indices.filterMap (offsets[·]?))
    verdict = .impossible ∧ core.Sublist (List.range offsets.length) ∧ core ≠ [] ∧
      ¬ works core ∧ ∀ ys, ys.Sublist core → ys.length < core.length → works ys

theorem explainSync_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    plan.ExplanationSpec through trace offsets (plan.explainSync through trace offsets) := by
  unfold explainSync
  cases hit : plan.synchronize through trace offsets with
  | issues | invalidOffset | assigned => exact hit
  | impossible =>
    have spec := plan.synchronize_spec through trace offsets
    rw [hit,SyncSpec] at spec
    have bad : ¬ plan.CanSync trace offsets := fun ⟨xs,ok⟩ => by simp [spec.2.2] at ok
    have cap := (plan.matching trace).solve_spec
    dsimp only
    split
    · rename_i rules eq
      rw [eq,Matching.ResultSpec] at cap
      exact ⟨hit,cap⟩
    · rename_i rules eq
      rw [eq,Matching.ResultSpec] at cap
      exact ⟨hit,cap⟩
    · have minimal := Assignment.isolate_spec _ _ (plan.testOffsets_iff trace offsets)
        (fun sub ok => plan.canSync_sublist (sub.filterMap _) ok) (List.range offsets.length)
        (by simpa only [allOffsets] using bad)
      dsimp only at minimal ⊢
      generalize eq : Assignment.isolate _ (List.range offsets.length) = core at minimal ⊢
      obtain ⟨sub,fail,smaller⟩ := minimal
      split
      · rename_i empty
        have nil : core = [] := by simpa using empty
        rw [nil,List.filterMap_nil,canSync_nil] at fail
        exact ⟨hit,fail⟩
      · exact ⟨hit,sub,by simpa using ‹¬ core.isEmpty = true›,fail,smaller⟩

/-- An assignment after dropping one timing constraint from a conflict.
The adjustment applies to these owners only. -/
structure ConflictWitness (E C I : Type) where
  source : CueRule E C I
  target : CueRule E C I
  owners : List Nat
  adjustment : OffsetBudget
  remaining : List Offset

/-- Inspect one index from an `explainSync` conflict. Keep the other offsets
in the conflict and all original count and eligibility checks. -/
def conflictWitness? (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (core : List Nat) (index : Nat) : Option (ConflictWitness E C I) := do
  guard (index ∈ core)
  guard (core.all fun i => offsets[i]?.any (Offset.valid plan.rules.length))
  let o ← offsets[index]?
  let source ← plan.rules[o.source]?
  let target ← plan.rules[o.target]?
  let rest := (core.erase index).filterMap (offsets[·]?)
  let owners ← (plan.matching trace).solvePairs (offsetCheck trace rest)
  return ⟨source,target,owners,o.required trace owners,rest⟩

theorem conflictWitness_spec {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {offsets : List Offset} {core : List Nat} {index : Nat}
    (hit : plan.explainSync through trace offsets = .conflict core) (mem : index ∈ core) :
    ∃ w o, plan.conflictWitness? trace offsets core index = some w ∧
      offsets[index]? = some o ∧ plan.rules[o.source]? = some w.source ∧
      plan.rules[o.target]? = some w.target ∧ w.adjustment = o.required trace w.owners ∧
      (plan.matching trace).acceptsPairs
        (offsetCheck trace ((core.erase index).filterMap (offsets[·]?))) w.owners ∧
      (plan.matching trace).acceptsPairs
        (offsetCheck trace (core.filterMap (offsets[·]?))) w.owners = false := by
  have diag := plan.explainSync_spec through trace offsets
  rw [hit,ExplanationSpec] at diag
  obtain ⟨bad,sub,nonempty,fail,smaller⟩ := diag
  have valid := plan.synchronize_spec through trace offsets
  rw [bad,SyncSpec] at valid
  have checked : (core.all fun i => offsets[i]?.any (Offset.valid plan.rules.length)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have h := List.getElem?_eq_getElem (List.mem_range.mp (sub.subset hi))
    rw [h]
    exact valid.2.1 _ (List.mem_of_getElem? h)
  have bound := List.mem_range.mp (sub.subset mem)
  have found := List.getElem?_eq_getElem bound
  have checks := valid.2.1 _ (List.mem_of_getElem? found)
  simp only [Offset.valid,Bool.and_eq_true,decide_eq_true_eq] at checks
  have source := List.getElem?_eq_getElem checks.1.1
  have target := List.getElem?_eq_getElem checks.1.2
  have shorter : (core.erase index).length < core.length := by
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_iff.mpr nonempty
    omega
  let rest := (core.erase index).filterMap (offsets[·]?)
  have spec := (plan.matching trace).solvePairs_spec (offsetCheck trace rest)
  cases eq : (plan.matching trace).solvePairs (offsetCheck trace rest) with
  | none =>
    rw [eq] at spec
    obtain ⟨xs,ok⟩ := smaller _ List.erase_sublist shorter
    exact (Bool.eq_false_iff.mp (spec xs) ok).elim
  | some owners =>
    rw [eq] at spec
    refine ⟨⟨_,_,owners,offsets[index].required trace owners,rest⟩,_,?_,found,source,target,
      rfl,spec,Bool.eq_false_iff.mpr (fun ok => fail ⟨owners,ok⟩)⟩
    unfold rest at eq
    simp [conflictWitness?,guard,mem,checked,found,source,target,eq,rest]

/-- Put the adjusted offset first and keep the rest of the isolated conflict. -/
def ConflictWitness.repaired (w : ConflictWitness E C I) :=
  w.adjustment.full :: w.remaining

theorem conflictWitness_adjustment_iff {trace : Timeline Nat (Cue E C I)}
    {offsets : List Offset} {core : List Nat} {index : Nat} {w : ConflictWitness E C I}
    (hit : plan.conflictWitness? trace offsets core index = some w) (early late : Nat) :
    (plan.matching trace).acceptsPairs (offsetCheck trace
      (w.adjustment.offset.extend early late :: w.remaining)) w.owners ↔
      w.adjustment.early ≤ early ∧ w.adjustment.late ≤ late := by
  simp only [conflictWitness?,guard] at hit
  split at hit
  case isFalse => contradiction
  rename_i mem
  split at hit
  case isFalse => contradiction
  rename_i valid
  simp only [bind,Option.bind_eq_some_iff, pure,Option.some.injEq] at hit
  obtain ⟨_,_,_,_,o,found,_,_,_,_,owners,solved,rfl⟩ := hit
  have check := List.all_eq_true.mp valid index mem
  rw [found] at check
  simp [Offset.valid] at check
  have spec := (plan.matching trace).solvePairs_spec
    (offsetCheck trace ((core.erase index).filterMap (offsets[·]?)))
  rw [solved] at spec
  exact plan.accepts_extension_iff trace owners _ spec o check.2 early late

theorem conflictWitness_repaired {trace : Timeline Nat (Cue E C I)}
    {offsets : List Offset} {core : List Nat} {index : Nat} {w : ConflictWitness E C I}
    (hit : plan.conflictWitness? trace offsets core index = some w) :
    (plan.matching trace).acceptsPairs (offsetCheck trace w.repaired) w.owners :=
  (plan.conflictWitness_adjustment_iff hit _ _).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩

end Gamelib.CuePlan
