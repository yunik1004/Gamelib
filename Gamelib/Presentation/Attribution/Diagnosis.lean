import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Isolation
import Gamelib.Presentation.Attribution.Adjustment
import Gamelib.Presentation.Attribution.Search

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

inductive CauseFailure (I : Type) where
  | issues (errors : List (CueIssue I))
  | shortage (rules outputs : List Nat) (minimum : Nat)
  | overload (rules outputs : List Nat) (maximum : Nat)
  | unassignable
  deriving Repr, DecidableEq

/-- Report plan errors first, then the first local problem for each output. -/
def causeIssues (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :=
  plan.assignmentIssues through [] ++ trace.zipIdx.filterMap fun (c,i) =>
    if through < c.atTime then some (.future i)
    else match plan.catalog.issue c.event.asset c.event.channel with
      | some reason => some (.binding i reason)
      | none => if (plan.causeChoices through c).isEmpty then some (.unexpected i) else none

/-- Retain one bin per original rule and one row per original output. -/
def causeMatching (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) : Matching :=
  ⟨trace.map (fun c => (plan.causeChoices through c).map Prod.snd),plan.rules.map CueRule.count⟩

private def causeConflict (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    CauseFailure I :=
  match plan.causeIssues through trace with
  | e :: es => .issues (e :: es)
  | [] =>
    let m := plan.causeMatching through trace
    match m.solve with
    | .shortage rs => .shortage rs (m.itemsWhere (fun row => row.any rs.contains))
        (rs.map m.minimum).sum
    | .overload rs => .overload rs (m.itemsWhere (fun row => row.all rs.contains))
        (rs.map m.maximum).sum
    | _ => .unassignable

/-- Return a complete assignment or explain why the output counts cannot fit.
Indices are zero-based and refer to the supplied rules and outputs. -/
def diagnoseCauses (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    Except (CauseFailure I) (List (E × Nat)) :=
  match plan.explain? through trace with
  | some xs => .ok xs
  | none => .error (plan.causeConflict through trace)

theorem diagnoseCauses_eq (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    (plan.diagnoseCauses through trace).toOption = plan.explain? through trace := by
  unfold diagnoseCauses
  cases plan.explain? through trace <;> rfl

def CauseFailureSpec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    CauseFailure I → Prop :=
  let m := plan.causeMatching through trace
  fun failure => match failure with
  | .issues errors => errors = plan.causeIssues through trace ∧ errors ≠ []
  | .shortage rs outputs bound =>
    m.shortage rs ∧ outputs = m.itemsWhere (fun row => row.any rs.contains) ∧
      bound = (rs.map m.minimum).sum ∧ outputs.length < bound
  | .overload rs outputs bound =>
    m.overload rs ∧ outputs = m.itemsWhere (fun row => row.all rs.contains) ∧
      bound = (rs.map m.maximum).sum ∧ bound < outputs.length
  | .unassignable => plan.causeIssues through trace = [] ∧
    (∀ rs, m.solve ≠ .shortage rs ∧ m.solve ≠ .overload rs)

theorem diagnoseCauses_error {through : Nat} {trace : Timeline Nat (Cue (Option E) C I)}
    {failure : CauseFailure I} (bad : plan.diagnoseCauses through trace = .error failure) :
    (∀ xs, ¬ plan.Explains through trace xs) ∧ plan.CauseFailureSpec through trace failure := by
  have spec := plan.explain_spec through trace
  unfold diagnoseCauses at bad
  cases h : plan.explain? through trace <;> rw [h] at bad
  · rw [h] at spec
    cases bad
    refine ⟨spec,?_⟩
    unfold causeConflict
    split
    · exact ⟨by symm; assumption,by simp⟩
    · rename_i clean
      let m := plan.causeMatching through trace
      have checked := m.solve_spec
      dsimp only
      cases result : (plan.causeMatching through trace).solve <;>
        rw [show m.solve = _ from result] at checked
      · simp [CauseFailureSpec,clean,result]
      · exact ⟨checked,rfl,rfl,m.shortage_bound checked⟩
      · exact ⟨checked,rfl,rfl,m.overload_bound checked⟩
      · simp [CauseFailureSpec,clean,result]
      · simp [CauseFailureSpec,clean,result]
  · contradiction

theorem ExplainsWith.sublist {plan : CuePlan E C I} {through : Nat}
    {trace : Timeline Nat (Cue (Option E) C I)} {xs : List (E × Nat)}
    {full part : List Offset} (ok : plan.ExplainsWith through trace full xs)
    (sub : part.Sublist full) : plan.ExplainsWith through trace part xs := by
  cases part with
  | nil => rw [explainsWith_nil]; exact ok.1
  | cons o os =>
    cases full with
    | nil => simp at sub
    | cons p ps =>
      refine ⟨ok.1,fun r mem => ok.2.1 r (sub.subset mem),ok.2.2.imp ?_⟩
      intro a b yes
      simp only [causeLink,offsetCheck] at yes ⊢
      split at yes <;> simp_all only [List.all_eq_true,Bool.false_eq_true]
      exact fun r mem => yes r (sub.subset mem)

inductive TimedCauseFailure (I : Type) where
  | invalidOffset (index : Nat)
  | recording (failure : CauseFailure I)
  | conflict (indices : List Nat)
  deriving Repr, DecidableEq

private def fitsOffsets (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (indices : List Nat) :=
  (plan.explainWith? through trace (indices.filterMap (offsets[·]?))).isSome

/-- Isolate a timing conflict only when the recording admits an assignment
without offsets. Retain original constraint indices, including duplicates. -/
def diagnoseCausesWith (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) : Except (TimedCauseFailure I) (List (E × Nat)) :=
  match plan.explainWith? through trace offsets with
  | some xs => .ok xs
  | none =>
    match offsets.zipIdx.find? (fun (o,_) => !o.valid plan.rules.length) with
    | some (_,i) => .error (.invalidOffset i)
    | none =>
      match plan.diagnoseCauses through trace with
      | .error bad => .error (.recording bad)
      | .ok _ => .error (.conflict (Assignment.isolate (plan.fitsOffsets through trace offsets)
          (List.range offsets.length)))

theorem diagnoseCausesWith_eq (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    (plan.diagnoseCausesWith through trace offsets).toOption =
      plan.explainWith? through trace offsets := by
  unfold diagnoseCausesWith
  cases plan.explainWith? through trace offsets
  · dsimp only
    split
    · rfl
    · split <;> rfl
  · rfl

def TimedCauseFailureSpec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) : TimedCauseFailure I → Prop
  | .invalidOffset i => ∃ o, offsets[i]? = some o ∧ o.valid plan.rules.length = false
  | .recording bad => plan.diagnoseCauses through trace = .error bad
  | .conflict core =>
    let fits := fun ids : List Nat =>
      ∃ xs, plan.ExplainsWith through trace (ids.filterMap (offsets[·]?)) xs
    (∀ o ∈ offsets, o.valid plan.rules.length) ∧ core.Sublist (List.range offsets.length) ∧
      core ≠ [] ∧ ¬ fits core ∧ ∀ ys, ys.Sublist core → ys.length < core.length → fits ys

theorem diagnoseCausesWith_error {through : Nat} {trace : Timeline Nat (Cue (Option E) C I)}
    {offsets : List Offset} {bad : TimedCauseFailure I}
    (hit : plan.diagnoseCausesWith through trace offsets = .error bad) :
    (∀ xs, ¬ plan.ExplainsWith through trace offsets xs) ∧
      plan.TimedCauseFailureSpec through trace offsets bad := by
  unfold diagnoseCausesWith at hit
  split at hit
  · contradiction
  rename_i failed
  have spec := plan.explainWith_spec through trace offsets
  rw [failed] at spec
  refine ⟨spec,?_⟩
  split at hit
  · rename_i o i found
    cases hit
    exact ⟨o,List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found),
      by simpa using List.find?_some found⟩
  rename_i valid
  split at hit
  · cases hit
    assumption
  rename_i xs success
  cases hit
  have minimal := Assignment.isolate_spec (plan.fitsOffsets through trace offsets)
    (fun ids => ∃ ys, plan.ExplainsWith through trace (ids.filterMap (offsets[·]?)) ys)
    (fun _ => plan.explainWith_iff _ _ _)
    (fun sub ⟨ys,ok⟩ => ⟨ys,ok.sublist (sub.filterMap _)⟩)
    (List.range offsets.length) (by rw [allOffsets]; exact fun ⟨ys,ok⟩ => spec ys ok)
  obtain ⟨sub,fail,smaller⟩ := minimal
  refine ⟨?_,sub,?_,fail,smaller⟩
  · intro o mem
    obtain ⟨i,atO⟩ := List.mem_iff_getElem?.mp mem
    simpa using List.find?_eq_none.mp valid (o,i) (List.mem_zipIdx_iff_getElem?.mpr atO)
  · intro empty
    rw [empty,List.filterMap_nil,explainsWith_nil] at fail
    have base := plan.explain_spec through trace
    rw [← plan.diagnoseCauses_eq,success] at base
    exact fail ⟨xs,base⟩

/-- Drop one member of the isolated conflict. Constraints outside the
conflict stay excluded. All recording labels and count limits still apply. -/
def causeWitness? (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (core : List Nat) (index : Nat) :=
  if index ∈ core ∧ core.all (· < offsets.length) then
    plan.explainWith? through trace ((core.erase index).filterMap (offsets[·]?))
  else none

theorem causeWitness_spec {through : Nat} {trace : Timeline Nat (Cue (Option E) C I)}
    {offsets : List Offset} {core : List Nat} {index : Nat}
    (hit : plan.diagnoseCausesWith through trace offsets = .error (.conflict core))
    (mem : index ∈ core) :
    ∃ xs, plan.causeWitness? through trace offsets core index = some xs ∧
      plan.ExplainsWith through trace ((core.erase index).filterMap (offsets[·]?)) xs ∧
      ¬ plan.ExplainsWith through trace (core.filterMap (offsets[·]?)) xs := by
  have spec := (plan.diagnoseCausesWith_error hit).2
  rw [TimedCauseFailureSpec] at spec
  obtain ⟨_,sub,nonempty,bad,smaller⟩ := spec
  have short : (core.erase index).length < core.length := by
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_iff.mpr nonempty
    omega
  have good := smaller _ List.erase_sublist short
  have valid : core.all (· < offsets.length) := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    exact fun i h => List.mem_range.mp (sub.subset h)
  unfold causeWitness?
  rw [ite_eq_left ⟨mem,valid⟩]
  obtain ⟨xs,h⟩ := Option.isSome_iff_exists.mp ((plan.explainWith_iff _ _ _).mpr good)
  have ok := plan.explainWith_spec through trace ((core.erase index).filterMap (offsets[·]?))
  rw [h] at ok
  exact ⟨xs,h,ok,fun fail => bad ⟨xs,fail⟩⟩

end Gamelib.CuePlan
