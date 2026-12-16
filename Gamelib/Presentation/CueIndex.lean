import Gamelib.Core.Grouping
import Gamelib.Presentation.Feedback

namespace Gamelib.Catalog
variable {I C : Type} [DecidableEq C] [Ord I] (catalog : Catalog I C)

/-- Keep every row for an ID so duplicate declarations remain ambiguous. -/
structure Prepared (I C : Type) [Ord I] where
  private mk ::
  private entries : Std.TreeMap I (List (I × List C))

def prepare : Prepared I C := ⟨groupByKey Prod.fst catalog.entries⟩

def Prepared.issue (idx : Prepared I C) (key : I) (channel : C) :=
  Catalog.resolve (idx.entries.getD key []) channel

theorem prepare_eq [DecidableEq I] [Std.TransOrd I] [Std.LawfulEqOrd I] :
    catalog.prepare.issue = catalog.issue := by
  funext key channel
  simp only [prepare,Prepared.issue,issue,groupByKey_lookup]

end Gamelib.Catalog

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private theorem count_cause (r : CueRule E C I) (trace : Timeline Nat (Cue E C I)) :
    (trace.filter fun c => c.event.cause == r.trigger.event).countP r.accepts =
      trace.countP r.accepts := by
  induction trace with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.event.cause = r.trigger.event
    · simp [h,List.countP_cons,ih]
    · have no : r.accepts x = false := by simp [CueRule.accepts,h]
      simp [h,ih,no]

private theorem any_cause (c : Timed Nat (Cue E C I)) :
    ((plan.rules.filter fun r => r.trigger.event == c.event.cause).any fun r => r.accepts c) =
      plan.rules.any fun r => r.accepts c := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨r,⟨mem,_⟩,ok⟩
    exact ⟨r,mem,ok⟩
  · rintro ⟨r,mem,ok⟩
    refine ⟨r,⟨mem,?_⟩,ok⟩
    simp only [CueRule.accepts,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1.1.1.1.symm

variable [Ord E]

/-- Reuse rule groups and the asset lookup across recordings. -/
structure Prepared (E C I : Type) [Ord E] where
  private mk ::
  private rules : List (CueRule E C I)
  private byCause : Std.TreeMap E (List (CueRule E C I))
  private lookup : I → C → Option BindingIssue

def prepare [Ord I] : Prepared E C I :=
  ⟨plan.rules,groupByKey (fun r => r.trigger.event) plan.rules,plan.catalog.prepare.issue⟩

def Prepared.issues (idx : Prepared E C I) (through : Nat)
    (trace : Timeline Nat (Cue E C I)) (live := false) :=
  let events := groupByKey (fun c => c.event.cause) trace
  (idx.rules.zipIdx.flatMap fun (r,i) =>
    let localTrace := events.getD r.trigger.event []
    if live then checkLiveRule idx.lookup through localTrace r i
    else checkRule idx.lookup through localTrace r i) ++
  (trace.zipIdx.flatMap fun (c,i) =>
    checkEvent idx.lookup (idx.byCause.getD c.event.cause []) through c i)

/-- Index occurrence IDs only. Asset IDs need equality but no ordering. -/
def indexedIssues (through : Nat) (trace : Timeline Nat (Cue E C I)) (live := false) :=
  let idx : Prepared E C I :=
    ⟨plan.rules,groupByKey (fun r => r.trigger.event) plan.rules,plan.catalog.issue⟩
  idx.issues through trace live

variable [Std.TransOrd E] [Std.LawfulEqOrd E]

theorem indexedIssues_eq (through : Nat) (trace : Timeline Nat (Cue E C I)) (live : Bool) :
    plan.indexedIssues through trace live =
      if live then plan.liveIssues through trace else plan.issues through trace := by
  cases live <;> simp only [indexedIssues,Prepared.issues,groupByKey_lookup,liveIssues,issues,
    liveRuleIssues,ruleIssues,eventIssues,checkEvent,checkLiveRule,checkRule,
    plan.any_cause,count_cause,Bool.false_eq_true,ite_false,ite_true]

theorem prepare_issues_eq [Ord I] [Std.TransOrd I] [Std.LawfulEqOrd I]
    (through : Nat) (trace : Timeline Nat (Cue E C I)) (live : Bool) :
    plan.prepare.issues through trace live =
      if live then plan.liveIssues through trace else plan.issues through trace := by
  rw [← plan.indexedIssues_eq,prepare,Catalog.prepare_eq]
  rfl

end Gamelib.CuePlan
