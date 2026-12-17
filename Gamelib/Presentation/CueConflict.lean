import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Isolation
import Gamelib.Presentation.CueCompletion.Search
import Gamelib.Presentation.Attribution.Eligibility

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Rule indices address the original plan. Ignore out-of-range indices. -/
def selectRules (indices : List Nat) : CuePlan E C I :=
  { plan with rules := indices.filterMap (plan.rules[·]?) }

/-- Keep the outputs that at least one selected rule counts. -/
def relevant (trace : Timeline Nat (Cue E C I)) :=
  trace.filter fun x => plan.rules.any (fun r => r.accepts x)

theorem relevant_count (trace : Timeline Nat (Cue E C I)) (r : CueRule E C I)
    (mem : r ∈ plan.rules) :
    (plan.relevant trace).countP r.accepts = trace.countP r.accepts := by
  rw [relevant, List.countP_filter]
  apply List.countP_congr
  intro x _
  rw [Bool.and_eq_true]
  exact ⟨And.left,fun hit => ⟨hit,List.any_eq_true.mpr ⟨r,mem,hit⟩⟩⟩

private theorem relevant_again (rs : List (CueRule E C I)) (sub : rs.Sublist plan.rules)
    (trace : Timeline Nat (Cue E C I)) :
    ({ plan with rules := rs }).relevant (plan.relevant trace) =
      ({ plan with rules := rs }).relevant trace := by
  unfold relevant
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  constructor
  · exact And.left
  · intro hit
    obtain ⟨r,mem,h⟩ := List.any_eq_true.mp hit
    exact ⟨hit,List.any_eq_true.mpr ⟨r,sub.subset mem,h⟩⟩

variable (start through : Nat) (fixed : Timeline Nat (Cue E C I))

private theorem project (rs : List (CueRule E C I)) (sub : rs.Sublist plan.rules)
    (trace : Timeline Nat (Cue E C I)) (ok : plan.accepts through trace) :
    let smaller : CuePlan E C I := { plan with rules := rs }
    smaller.accepts through (smaller.relevant trace) := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp ok
  let smaller : CuePlan E C I := { plan with rules := rs }
  apply (smaller.accepts_iff _ _).mpr
  constructor
  · intro r mem
    obtain ⟨time,assets,count⟩ := rules r (sub.subset mem)
    refine ⟨time,assets,?_⟩
    rw [CueRule.satisfied,smaller.relevant_count trace r mem]
    exact count
  · intro x mem
    obtain ⟨old,hit⟩ := List.mem_filter.mp mem
    exact ⟨(events x old).1,List.any_eq_true.mp hit⟩

/-- Complete the selected rules with the original catalog and the relevant
part of the fixed recording. A single output may count for several rules. -/
def CanCompleteRules (indices : List Nat) : Prop :=
  let selected := plan.selectRules indices
  ∃ extra : Timeline Nat (Cue E C I),
    selected.accepts through (selected.relevant fixed ++ extra) ∧
    ∀ x ∈ extra, start ≤ x.atTime

private theorem down {xs ys : List Nat} (sub : ys.Sublist xs)
    (yes : plan.CanCompleteRules start through fixed xs) :
    plan.CanCompleteRules start through fixed ys := by
  let big := plan.selectRules xs
  let small := plan.selectRules ys
  have keep : small.rules.Sublist big.rules := sub.filterMap (plan.rules[·]?)
  obtain ⟨extra,ok,times⟩ := yes
  have pass : small.accepts through (small.relevant (big.relevant fixed ++ extra)) :=
    big.project through small.rules keep _ ok
  have eq : small.relevant (big.relevant fixed) = small.relevant fixed :=
    big.relevant_again small.rules keep fixed
  have split : small.relevant (big.relevant fixed ++ extra) =
      small.relevant (big.relevant fixed) ++ small.relevant extra := List.filter_append _ _
  rw [split,eq] at pass
  exact ⟨small.relevant extra,pass,fun x mem => times x (List.mem_filter.mp mem).1⟩

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem allRules (rs : List (CueRule E C I)) :
    (List.range rs.length).filterMap (rs[·]?) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,
      List.getElem?_cons_zero,List.filterMap_map,Function.comp_def,List.getElem?_cons_succ,ih]

private def passes (indices : List Nat) :=
  let selected := plan.selectRules indices
  selected.canComplete start through (selected.relevant fixed)

private theorem passes_iff (indices : List Nat) :
    plan.passes start through fixed indices ↔ plan.CanCompleteRules start through fixed indices :=
  (plan.selectRules indices).canComplete_iff _ _ _

inductive CompletionDiagnosis (E C I : Type) where
  | issues (errors : List (CueIssue I))
  | completed (additions : Timeline Nat (Cue E C I))
  | conflict (indices : List Nat)
  deriving Repr, DecidableEq

/-- Inspect invalid declarations and fixed events before isolating count conflicts. -/
def diagnoseCompletion : CompletionDiagnosis E C I :=
  match plan.assignmentIssues through fixed with
  | [] =>
    match plan.completion? start through fixed with
    | some extra => .completed extra
    | none => .conflict (Assignment.isolate (plan.passes start through fixed)
        (List.range plan.rules.length))
  | issues => .issues issues

private theorem clean (extra : Timeline Nat (Cue E C I))
    (ok : plan.accepts through (fixed ++ extra)) : plan.assignmentIssues through fixed = [] := by
  have pass : plan.assignmentIssues through (fixed ++ extra) = [] := by
    rw [assignmentIssues,(plan.issues_iff _ _).mpr ok]
    rfl
  obtain ⟨base,all⟩ := (plan.assignmentIssues_iff _ _).mp pass
  exact (plan.assignmentIssues_iff _ _).mpr
    ⟨base,fun x mem => all x (List.mem_append_left _ mem)⟩

/-- Removing any nonempty set of rules from the reported core restores feasibility. -/
def IsConflict (indices : List Nat) : Prop :=
  indices.Sublist (List.range plan.rules.length) ∧
  ¬plan.CanCompleteRules start through fixed indices ∧
  ∀ ys, ys.Sublist indices → ys.length < indices.length →
    plan.CanCompleteRules start through fixed ys

theorem diagnoseCompletion_spec :
    match plan.diagnoseCompletion start through fixed with
    | .issues errors => errors ≠ [] ∧ errors = plan.assignmentIssues through fixed ∧
        ∀ extra, ¬ plan.accepts through (fixed ++ extra)
    | .completed extra => plan.completion? start through fixed = some extra ∧
        plan.accepts through (fixed ++ extra) ∧ (∀ x ∈ extra, start ≤ x.atTime) ∧
        ∀ other : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ other) →
          (∀ x ∈ other, start ≤ x.atTime) → extra.length ≤ other.length
    | .conflict indices => plan.assignmentIssues through fixed = [] ∧
        plan.completion? start through fixed = none ∧
        plan.IsConflict start through fixed indices := by
  unfold diagnoseCompletion
  cases issue : plan.assignmentIssues through fixed with
  | cons x xs =>
    exact ⟨by simp,rfl,fun extra ok => List.cons_ne_nil _ _
      (issue.symm.trans (plan.clean through fixed extra ok))⟩
  | nil =>
    have result := plan.completion_spec start through fixed
    cases hit : plan.completion? start through fixed with
    | some extra =>
      rw [hit] at result
      exact ⟨rfl,result.1,fun x mem => (result.2.1 x mem).1,
        fun other => plan.completion_shortest start through fixed extra other hit⟩
    | none =>
      rw [hit] at result
      have whole : plan.selectRules (List.range plan.rules.length) = plan := by
        simp [selectRules,allRules]
      have keep : plan.relevant fixed = fixed := by
        apply List.filter_eq_self.mpr
        intro x mem
        exact List.any_eq_true.mpr (((plan.assignmentIssues_iff _ _).mp issue).2 x mem).2.2.1
      refine ⟨rfl,rfl,Assignment.isolate_spec _ _ (plan.passes_iff start through fixed)
        (plan.down start through fixed) _ ?_⟩
      unfold CanCompleteRules
      rw [whole]
      dsimp only
      rw [keep]
      exact fun ⟨extra,ok,times⟩ => result extra times ok

private theorem counts_relevant (r : CueRule E C I) (mem : r ∈ plan.rules)
    (extra : Timeline Nat (Cue E C I)) :
    r.satisfied (plan.relevant fixed ++ extra) = r.satisfied (fixed ++ extra) := by
  simp only [CueRule.satisfied,List.countP_append,plan.relevant_count fixed r mem]

private theorem violates (core : List Nat) (clean : plan.assignmentIssues through fixed = [])
    (bad : ¬plan.CanCompleteRules start through fixed core)
    (extra : Timeline Nat (Cue E C I)) (times : ∀ x ∈ extra, start ≤ x.atTime)
    (covered : ∀ x ∈ extra, x.atTime ≤ through ∧ ∃ r ∈ (plan.selectRules core).rules, r.accepts x) :
    ∃ r ∈ (plan.selectRules core).rules, ¬r.satisfied (fixed ++ extra) := by
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨extra,?_,times⟩
  let selected := plan.selectRules core
  apply (selected.accepts_iff _ _).mpr
  constructor
  · intro r mem
    obtain ⟨_,_,pos⟩ := List.mem_filterMap.mp mem
    obtain ⟨deadline,assets⟩ := plan.assignmentIssues_ready through fixed clean r
      (List.mem_of_getElem? pos)
    refine ⟨deadline,assets,?_⟩
    rw [selected.counts_relevant fixed r mem extra]
    exact Classical.byContradiction fun h => no ⟨r,mem,h⟩
  · intro x mem
    rcases List.mem_append.mp mem with old | added
    · obtain ⟨past,hit⟩ := List.mem_filter.mp old
      exact ⟨(((plan.assignmentIssues_iff through fixed).mp clean).2 x past).1,
        List.any_eq_true.mp hit⟩
    · exact covered x added

/-- Shortest additions after dropping one rule from the reported group.
Fixed outputs unrelated to the remaining rules are ignored. -/
def completionWitness? (core : List Nat) (index : Nat) :=
  let rest := plan.selectRules (core.erase index)
  if index ∈ core then rest.completion? start through (rest.relevant fixed) else none

theorem completionWitness_spec {core : List Nat} {index : Nat}
    (hit : plan.diagnoseCompletion start through fixed = .conflict core) (mem : index ∈ core) :
    let rest := plan.selectRules (core.erase index)
    ∃ extra r, plan.completionWitness? start through fixed core index = some extra ∧
      plan.rules[index]? = some r ∧ ¬r.satisfied (fixed ++ extra) ∧
      rest.accepts through (rest.relevant fixed ++ extra) ∧
      (∀ s ∈ rest.rules, s.satisfied (fixed ++ extra)) ∧
      (∀ x ∈ extra, start ≤ x.atTime ∧ x.atTime ≤ through) ∧
      ∀ other : Timeline Nat (Cue E C I), rest.accepts through (rest.relevant fixed ++ other) →
        (∀ x ∈ other, start ≤ x.atTime) → extra.length ≤ other.length := by
  have spec := plan.diagnoseCompletion_spec start through fixed
  rw [hit] at spec
  obtain ⟨clean,_,_,bad,smaller⟩ := spec
  let rest := plan.selectRules (core.erase index)
  have feasible := smaller (core.erase index) List.erase_sublist
    (by rw [List.length_erase_of_mem mem]; have := List.length_pos_of_mem mem; omega)
  have result := rest.completion_spec start through (rest.relevant fixed)
  cases found : rest.completion? start through (rest.relevant fixed) with
  | none =>
    rw [found] at result
    obtain ⟨xs,ok,times⟩ := feasible
    exact (result xs times ok).elim
  | some extra =>
    rw [found] at result
    obtain ⟨pass,times,_⟩ := result
    obtain ⟨rules,events⟩ := (rest.accepts_iff _ _).mp pass
    have kept (s : CueRule E C I) (hs : s ∈ rest.rules) : s.satisfied (fixed ++ extra) := by
      rw [← rest.counts_relevant fixed s hs extra]
      exact (rules s hs).2.2
    have sub : rest.rules.Sublist (plan.selectRules core).rules :=
      List.erase_sublist.filterMap (plan.rules[·]?)
    obtain ⟨r,member,fails⟩ := plan.violates start through fixed core clean bad extra
      (fun x hx => (times x hx).1) (by
        intro x hx
        obtain ⟨time,s,hs,accept⟩ := events x (List.mem_append_right _ hx)
        exact ⟨time,s,sub.subset hs,accept⟩)
    obtain ⟨j,hj,pos⟩ := List.mem_filterMap.mp member
    have same : j = index := by
      apply Classical.byContradiction
      intro ne
      exact fails (kept r (List.mem_filterMap.mpr ⟨j,(List.mem_erase_of_ne ne).mpr hj,pos⟩))
    subst j
    exact ⟨extra,r,by simpa only [completionWitness?,ite_eq_left mem] using found,
      pos,fails,pass,kept,times,fun other => rest.completion_shortest start through _ extra other found⟩

end Gamelib.CuePlan
