import Gamelib.Presentation.Attribution.Offsets
import Gamelib.Presentation.Feedback.Lag
import Gamelib.Presentation.Feedback.LagReport
import Gamelib.Presentation.Feedback.Plan

/-! Check relative timing when one recorded cue can satisfy several rules. -/

namespace Gamelib.CueRule
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]

theorem lagIssues_eq_nil (source target : CueRule E C I)
    (trace : Timeline Nat (Cue E C I)) (lag : Interval Int) :
    source.lagIssues target trace lag = [] ↔ source.withinLag target trace lag :=
  (source.lagIssues_eq_nil_iff target trace lag).trans (source.withinLag_iff target trace lag).symm

end Gamelib.CueRule

namespace Gamelib.CuePlan

/-- The index identifies an entry in the offset list. Pair indices refer to the recording. -/
inductive OffsetIssue where
  | invalid (index : Nat)
  | outside (index : Nat) (pair : CueRule.LagIssue)
  deriving DecidableEq, Repr

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (trace : Timeline Nat (Cue E C I))

/-- Look up distinct source and target rules. Equal or invalid indices give none. -/
def rulePair? (o : Offset) : Option (CueRule E C I × CueRule E C I) :=
  if o.source = o.target then none else
    plan.rules[o.source]?.bind fun a => plan.rules[o.target]?.map (a,·)

private def meetsOffset (o : Offset) :=
  (plan.rulePair? o).any fun (a,b) => a.withinLag b trace o.lag

/-- Check a closed recording and every pair of responses accepted by the two
rules of each offset. Reject equal or out-of-range rule indices. -/
def acceptsWithOffsets (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :=
  plan.accepts through trace && offsets.all (plan.meetsOffset trace)

/-- Report violations of a single offset with its original list index. -/
def reportOffset (o : Offset) (i : Nat) : List OffsetIssue :=
  match plan.rulePair? o with
  | none => [.invalid i]
  | some (a,b) => (a.lagIssues b trace o.lag).map (.outside i)

/-- Report invalid offsets and every offending pair in offset order. For each
offset, visit source events in recording order, then targets in recording order.
Use `issues` separately for binding, deadline and count errors. -/
def offsetIssues (offsets : List Offset) :=
  offsets.zipIdx.flatMap fun (o,i) => plan.reportOffset trace o i

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem rulePair?_eq_none (o : Offset) :
    plan.rulePair? o = none ↔ ¬o.valid plan.rules.length := by
  by_cases same : o.source = o.target
  · simp [rulePair?,same,Offset.valid]
  by_cases ha : o.source < plan.rules.length <;>
    by_cases hb : o.target < plan.rules.length <;> simp [rulePair?,Offset.valid,same,ha,hb]

theorem invalid_mem_offsetIssues (offsets : List Offset) (i : Nat) :
    .invalid i ∈ plan.offsetIssues trace offsets ↔
      ∃ o, offsets[i]? = some o ∧ ¬o.valid plan.rules.length := by
  simp only [offsetIssues,List.mem_flatMap,Prod.exists,List.mem_zipIdx_iff_getElem?,
    ← rulePair?_eq_none]
  apply exists_congr
  intro o
  cases h : plan.rulePair? o <;> simp [reportOffset,h]

theorem outside_mem_offsetIssues (offsets : List Offset) (i : Nat) (pair : CueRule.LagIssue) :
    .outside i pair ∈ plan.offsetIssues trace offsets ↔
      ∃ o r s, offsets[i]? = some o ∧ o.source ≠ o.target ∧
        plan.rules[o.source]? = some r ∧ plan.rules[o.target]? = some s ∧
        pair ∈ r.lagIssues s trace o.lag := by
  simp only [offsetIssues,List.mem_flatMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  apply exists_congr
  intro o
  by_cases same : o.source = o.target
  · simp [reportOffset,rulePair?,same]
  cases ha : plan.rules[o.source]? <;> cases hb : plan.rules[o.target]? <;>
    simp [reportOffset,rulePair?,same,ha,hb]

private theorem reportOffset_eq_nil (o : Offset) (i : Nat) :
    plan.reportOffset trace o i = [] ↔ plan.meetsOffset trace o := by
  unfold reportOffset meetsOffset
  cases plan.rulePair? o with
  | none => simp
  | some p => cases p; simp [CueRule.lagIssues_eq_nil]

private theorem meetsOffset_iff (o : Offset) :
    plan.meetsOffset trace o ↔ o.valid plan.rules.length ∧
      ∀ r s, plan.rules[o.source]? = some r → plan.rules[o.target]? = some s →
        ∀ a ∈ trace, r.accepts a → ∀ b ∈ trace, s.accepts b →
          o.lag.contains ((b.atTime : Int) - a.atTime) := by
  by_cases same : o.source = o.target
  · simp [meetsOffset,rulePair?,same,Offset.valid]
  by_cases ha : o.source < plan.rules.length
  · by_cases hb : o.target < plan.rules.length
    · simp [meetsOffset,rulePair?,same,Offset.valid,ha,hb,
        CueRule.withinLag_iff]
    · simp [meetsOffset,rulePair?,same,Offset.valid,hb]
  · simp [meetsOffset,rulePair?,same,Offset.valid,ha]

theorem acceptsWithOffsets_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    plan.acceptsWithOffsets through trace offsets ↔ plan.accepts through trace ∧
      ∀ o ∈ offsets, o.valid plan.rules.length ∧
        ∀ r s, plan.rules[o.source]? = some r → plan.rules[o.target]? = some s →
          ∀ a ∈ trace, r.accepts a → ∀ b ∈ trace, s.accepts b →
            o.lag.contains ((b.atTime : Int) - a.atTime) := by
  simp only [acceptsWithOffsets,Bool.and_eq_true,List.all_eq_true,meetsOffset_iff]

@[simp] theorem acceptsWithOffsets_nil (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.acceptsWithOffsets through trace [] = plan.accepts through trace := by
  simp [acceptsWithOffsets]

/-- Relaxing the lead and delay limits independently preserves an accepted recording. -/
theorem acceptsWithOffsets_extend {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {offsets : List Offset} (ok : plan.acceptsWithOffsets through trace offsets)
    (early late : Nat) :
    plan.acceptsWithOffsets through trace (offsets.map (Offset.extend early late)) := by
  obtain ⟨base,pairs⟩ := (plan.acceptsWithOffsets_iff through trace offsets).mp ok
  refine (plan.acceptsWithOffsets_iff ..).mpr ⟨base,?_⟩
  intro o h
  obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨valid,allowed⟩ := pairs original mem
  refine ⟨valid,?_⟩
  intro r s hr hs a ha first b hb second
  have bound := allowed r s hr hs a ha first b hb second
  simp only [Offset.extend,Interval.contains] at bound ⊢
  omega

theorem issuesWithOffsets_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    plan.issues through trace = [] ∧ plan.offsetIssues trace offsets = [] ↔
      plan.acceptsWithOffsets through trace offsets := by
  have aux (xs : List Offset) (n : Nat) :
      ((xs.zipIdx n).flatMap fun (o,i) => plan.reportOffset trace o i) = [] ↔
        xs.all (plan.meetsOffset trace) := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih => simp [List.zipIdx_cons,reportOffset_eq_nil,ih]
  simp only [issues_iff,offsetIssues,aux,acceptsWithOffsets,Bool.and_eq_true]

end Gamelib.CuePlan
