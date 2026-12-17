import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private def keepAssignment : CueIssue I → Bool
  | .count i _ => plan.rules[i]?.any (fun r => r.count.last == 0)
  | _ => true

/-- Keep all recording diagnostics except positive-cap counts, which depend on
attribution. A zero cap forbids a matching cue even if another rule accepts it. -/
def assignmentIssues (through : Nat) (trace : Timeline Nat (Cue E C I)) :=
  (plan.issues through trace).filter plan.keepAssignment

/-- Local requirements before assigning outputs to individual rules. -/
def Admissible (through : Nat) (c : Timed Nat (Cue E C I)) : Prop :=
  c.atTime ≤ through ∧ plan.catalog.issue c.event.asset c.event.channel = none ∧
    (∃ r ∈ plan.rules, r.accepts c) ∧
    ∀ r ∈ plan.rules, r.count.last = 0 → ¬ r.accepts c

instance instDecidableAdmissible (through : Nat) (c : Timed Nat (Cue E C I)) :
    Decidable (plan.Admissible through c) := by
  unfold Admissible
  infer_instance

private theorem assigned_rule (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) (pos : plan.rules[i]? = some r) :
    (plan.ruleIssues through trace r i).filter plan.keepAssignment = [] ↔
    (plan.ruleIssues through [] r i).filter plan.keepAssignment = [] ∧
      (r.count.last = 0 → ∀ c ∈ trace, ¬ r.accepts c) := by
  have bound := r.count.ordered
  rw [← List.countP_eq_zero]
  simp only [ruleIssues,checkRule,List.filter_append,List.append_eq_nil_iff,List.countP_nil]
  split
  · simp [keepAssignment]
  · by_cases h : r.count.contains 0 <;> simp only [h,↓reduceIte] <;> split <;>
      simp [keepAssignment,pos,Interval.contains,-List.countP_eq_zero] at * <;> grind

private theorem assigned_event (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :
    (plan.eventIssues through c i).filter plan.keepAssignment = [] ↔
      c.atTime ≤ through ∧ plan.catalog.issue c.event.asset c.event.channel = none ∧
      ∃ r ∈ plan.rules, r.accepts c := by
  unfold eventIssues checkEvent
  cases h : plan.catalog.issue c.event.asset c.event.channel <;>
    split <;> split <;> simp_all [keepAssignment,List.any_eq_true] <;> grind

theorem assignmentIssues_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.assignmentIssues through trace = [] ↔
      plan.assignmentIssues through [] = [] ∧ ∀ c ∈ trace, plan.Admissible through c := by
  simp only [assignmentIssues,issues,List.filter_append,List.filter_flatMap,
    List.append_eq_nil_iff,List.flatMap_eq_nil_iff,Prod.forall,List.mem_zipIdx_iff_getElem?,
    List.zipIdx_nil,List.not_mem_nil,false_implies,implies_true,and_true,plan.assigned_event]
  simp only [Admissible,List.mem_iff_getElem?]
  constructor
  · rintro ⟨rules,events⟩
    refine ⟨fun r i pos => ((plan.assigned_rule through trace r i pos).mp (rules r i pos)).1,?_⟩
    rintro c ⟨j,pos⟩
    obtain ⟨time,asset,r⟩ := events c j pos
    refine ⟨time,asset,?_,?_⟩
    · simpa only [List.mem_iff_getElem?] using r
    · rintro x ⟨i,h⟩ zero
      exact ((plan.assigned_rule through trace x i h).mp (rules x i h)).2 zero c
        (List.mem_of_getElem? pos)
  · rintro ⟨rules,events⟩
    refine ⟨fun r i pos => (plan.assigned_rule through trace r i pos).mpr
      ⟨rules r i pos,fun zero c mem => (events c (List.mem_iff_getElem?.mp mem)).2.2.2 r
        ⟨i,pos⟩ zero⟩,?_⟩
    intro c j pos
    have h := events c ⟨j,pos⟩
    exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- A clean recording check certifies the deadline and every declared variant,
including variants that were never recorded. -/
theorem assignmentIssues_ready (through : Nat) (trace : Timeline Nat (Cue E C I))
    (ok : plan.assignmentIssues through trace = []) (r : CueRule E C I) (mem : r ∈ plan.rules) :
    r.trigger.atTime + r.delay.last ≤ through ∧
    ∀ v ∈ r.variants, plan.catalog.issue v r.channel = none := by
  have clean := ((plan.assignmentIssues_iff through trace).mp ok).1
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  simp only [assignmentIssues,issues,List.zipIdx_nil,List.flatMap_nil,List.append_nil,
    List.filter_flatMap,List.flatMap_eq_nil_iff] at clean
  have check := clean (r,i) (List.mem_zipIdx_iff_getElem?.mpr pos)
  simp only [ruleIssues,checkRule,variantIssues,List.filter_append,List.append_eq_nil_iff] at check
  constructor
  · by_cases late : r.trigger.atTime + r.delay.last > through
    · simp [late,keepAssignment] at check
    · omega
  · intro v hv
    cases hit : plan.catalog.issue v r.channel with
    | none => rfl
    | some err =>
      have issue : CueIssue.variant i v err ∈
          (r.variants.eraseDups.filterMap fun x =>
            (plan.catalog.issue x r.channel).map (.variant i x ·)).filter plan.keepAssignment :=
        List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨v,List.mem_eraseDups.mpr hv,by simp [hit]⟩,rfl⟩
      rw [check.1.1] at issue
      contradiction

private def fitsCause (output : Timed Nat (Cue (Option E) C I)) (r : CueRule E C I) :=
  let cause := r.trigger.event
  (output.event.cause.isNone || output.event.cause == some cause) &&
    r.accepts ⟨output.atTime,cause,output.event.channel,output.event.asset⟩

/-- Candidate (cause, rule index) pairs for one output. A known cause is
binding. A zero cap excludes that cause even if a second rule permits it. -/
def causeChoices (through : Nat) (output : Timed Nat (Cue (Option E) C I)) :
    List (E × Nat) :=
  if through < output.atTime || (plan.catalog.issue output.event.asset output.event.channel).isSome
  then []
  else
    let matchesCause := fitsCause output
    let banned := plan.rules.filterMap fun r =>
      if r.count.last == 0 && matchesCause r then some r.trigger.event else none
    plan.rules.zipIdx.filterMap fun (r,i) =>
      if matchesCause r && !banned.contains r.trigger.event then some (r.trigger.event,i)
      else none

theorem rule_of_mem_causeChoices {through : Nat} {c : Timed Nat (Cue (Option E) C I)}
    {cause : E} {j : Nat} (mem : (cause,j) ∈ plan.causeChoices through c) :
    ∃ r, plan.rules[j]? = some r ∧ r.trigger.event = cause ∧
      (c.event.cause = none ∨ c.event.cause = some cause) ∧
      r.accepts ⟨c.atTime,cause,c.event.channel,c.event.asset⟩ := by
  unfold causeChoices at mem
  split at mem
  · contradiction
  · obtain ⟨⟨r,k⟩,atR,hit⟩ := List.mem_filterMap.mp mem
    simp [fitsCause] at hit
    obtain ⟨⟨⟨known,accept⟩,_⟩,rfl,rfl⟩ := hit
    exact ⟨r,List.mem_zipIdx_iff_getElem?.mp atR,rfl,known,accept⟩

/-- Retain every recorded cause when passing a labeled trace to the inference API. -/
def knownCause (c : Timed Nat (Cue E C I)) : Timed Nat (Cue (Option E) C I) :=
  ⟨c.atTime,some c.event.cause,c.event.channel,c.event.asset⟩

private theorem fits_known (c : Timed Nat (Cue E C I)) (r : CueRule E C I) :
    fitsCause (knownCause c) r = r.accepts c := by
  apply Bool.eq_iff_iff.mpr
  simp [fitsCause,knownCause,CueRule.accepts]
  grind

theorem causeChoices_known (through : Nat) (c : Timed Nat (Cue E C I)) :
    let row := plan.causeChoices through (knownCause c)
    (row ≠ [] → plan.Admissible through c) ∧
      (plan.Admissible through c → row.map Prod.snd =
        plan.rules.zipIdx.filterMap fun (r,i) => if r.accepts c then some i else none) := by
  simp only [causeChoices,fits_known]
  split
  · rename_i bad
    simp [Admissible,knownCause] at *
    grind
  rename_i good
  simp [knownCause] at good
  let banned := plan.rules.filterMap fun r =>
    if r.count.last == 0 && r.accepts c then some r.trigger.event else none
  constructor
  · intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨⟨r,i⟩,pos,hit⟩ := List.mem_filterMap.mp hx
    simp only [Option.ite_none_right_eq_some] at hit
    rw [Bool.and_eq_true,Bool.not_eq_true'] at hit
    have yes : r.accepts c := hit.1.1
    have no : r.trigger.event ∉ banned := fun mem => Bool.eq_false_iff.mp hit.1.2 (List.contains_iff_mem.mpr mem)
    refine ⟨Nat.le_of_not_lt (of_decide_eq_false good.1),good.2,⟨r,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp pos),yes⟩,?_⟩
    intro rule mem zero ok
    apply no
    apply List.mem_filterMap.mpr
    refine ⟨rule,mem,?_⟩
    have eq : rule.trigger.event = r.trigger.event := by
      simp only [CueRule.accepts,Bool.and_eq_true,beq_iff_eq] at yes ok
      exact ok.1.1.1.1.symm.trans yes.1.1.1.1
    simp [zero,ok,eq]
  · intro valid
    have empty : banned = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro r mem
      simp
      exact fun z => Bool.eq_false_iff.mpr (valid.2.2.2 r mem z)
    rw [List.map_filterMap]
    apply congrArg (fun f => plan.rules.zipIdx.filterMap f)
    funext x
    obtain ⟨r,i⟩ := x
    unfold banned at empty
    simp only [empty]
    cases r.accepts c <;> simp

end Gamelib.CuePlan
