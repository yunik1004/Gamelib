import Gamelib.Presentation.Feedback.Catalog
import Gamelib.Presentation.Feedback.Rules
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

inductive CueIssue (I : Type) where
  | variant (rule : Nat) (asset : I) (reason : BindingIssue)
  | noVariants (rule : Nat)
  | unfinished (rule deadline : Nat)
  | count (rule actual : Nat)
  | future (event : Nat)
  | binding (event : Nat) (reason : BindingIssue)
  | unexpected (event : Nat)
  deriving DecidableEq, Repr

/-- The asset catalog and the response rules for one recording. -/
structure CuePlan (E C I : Type) where
  catalog : Catalog I C
  rules : List (CueRule E C I)

namespace CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Check the bindings of distinct variants and reject an empty required set. -/
def variantIssues (lookup : I → C → Option BindingIssue)
    (r : CueRule E C I) (i : Nat) : List (CueIssue I) :=
  let variants := r.variants.eraseDups.filterMap fun v =>
    (lookup v r.channel).map (.variant i v ·)
  let empty := if r.variants.isEmpty && r.count.first > 0 then [CueIssue.noVariants i] else []
  variants ++ empty

def checkRule (lookup : I → C → Option BindingIssue) (through : Nat)
    (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) : List (CueIssue I) :=
  let deadline := r.trigger.atTime + r.delay.last
  let n := trace.countP r.accepts
  variantIssues lookup r i ++ (if deadline > through then [.unfinished i deadline]
    else if r.count.contains n then [] else [.count i n])

def checkEvent (lookup : I → C → Option BindingIssue) (rules : List (CueRule E C I))
    (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :
    List (CueIssue I) :=
  (if through < c.atTime then [.future i] else []) ++
  ((lookup c.event.asset c.event.channel).map (.binding i ·)).toList ++
  (if rules.any (fun r => r.accepts c) then [] else [.unexpected i])

def checkLiveRule (lookup : I → C → Option BindingIssue) (through : Nat)
    (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) : List (CueIssue I) :=
  if r.trigger.atTime + r.delay.last ≤ through then checkRule lookup through trace r i
  else
    let n := trace.countP r.accepts
    variantIssues lookup r i ++ (if n > r.count.last then [.count i n] else [])

def ruleIssues (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) := checkRule plan.catalog.issue through trace r i

def eventIssues (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :=
  checkEvent plan.catalog.issue plan.rules through c i

def liveRuleIssues (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) := checkLiveRule plan.catalog.issue through trace r i

/-- Validate a closed recording. Rule and event indices refer to the original lists. -/
def issues (through : Nat) (trace : Timeline Nat (Cue E C I)) : List (CueIssue I) :=
  (plan.rules.zipIdx.flatMap fun (r,i) => plan.ruleIssues through trace r i) ++
  (trace.zipIdx.flatMap fun (c,i) => plan.eventIssues through c i)

/-- Check all declared alternatives, count windows and every output occurrence. -/
def accepts (through : Nat) (trace : Timeline Nat (Cue E C I)) :=
  plan.rules.all (fun r => r.trigger.atTime + r.delay.last ≤ through &&
    r.variants.all (fun v => (plan.catalog.issue v r.channel).isNone) && r.satisfied trace) &&
    trace.all (fun c => c.atTime ≤ through && plan.rules.any (fun r => r.accepts c))

theorem accepts_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.accepts through trace ↔
      (∀ r ∈ plan.rules, r.trigger.atTime + r.delay.last ≤ through ∧
        (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧ r.satisfied trace) ∧
      ∀ c ∈ trace, c.atTime ≤ through ∧ ∃ r ∈ plan.rules, r.accepts c := by
  simp [accepts,List.any_eq_true,and_assoc]

/-- Every output in an accepted recording has an unambiguous asset binding
for its channel. -/
theorem bound {through : Nat} {trace : Timeline Nat (Cue E C I)}
    (h : plan.accepts through trace) (c : Timed Nat (Cue E C I)) (hc : c ∈ trace) :
    plan.catalog.issue c.event.asset c.event.channel = none := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff through trace).mp h
  obtain ⟨r,member,accepted⟩ := (events c hc).2
  simp only [CueRule.accepts,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at accepted
  rw [accepted.1.1.1.2]
  exact (rules r member).2.1 _ accepted.1.1.2

omit [DecidableEq I] in
private theorem indexed {X : Type} (xs : List X) (f : X → Nat → List (CueIssue I))
    (p : X → Prop) (ok : ∀ x i, f x i = [] ↔ p x) (n : Nat) :
    ((xs.zipIdx n).flatMap fun (x,i) => f x i) = [] ↔ ∀ x ∈ xs, p x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.zipIdx_cons,ok,ih]

private theorem rule_ok (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) :
    plan.ruleIssues through trace r i = [] ↔
      r.trigger.atTime + r.delay.last ≤ through ∧
      (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧ r.satisfied trace := by
  have enough : r.satisfied trace → r.variants = [] → r.count.first = 0 := by
    intro passed empty
    have zero : trace.countP r.accepts = 0 := List.countP_eq_zero.mpr (by
      simp [CueRule.accepts,empty])
    have := (r.satisfied_iff trace).mp passed
    omega
  unfold ruleIssues checkRule variantIssues
  simp only [List.append_eq_nil_iff,List.filterMap_eq_nil_iff,List.mem_eraseDups,
    Option.map_eq_none_iff]
  unfold CueRule.satisfied at *
  simp only [decide_eq_true_eq] at enough
  split <;> split <;> simp <;> grind

private theorem event_ok (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :
    plan.eventIssues through c i = [] ↔
      c.atTime ≤ through ∧ plan.catalog.issue c.event.asset c.event.channel = none ∧
      ∃ r ∈ plan.rules, r.accepts c := by
  unfold eventIssues checkEvent
  split <;> split <;> simp_all [List.any_eq_true] <;> grind

theorem issues_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.issues through trace = [] ↔ plan.accepts through trace := by
  unfold issues
  rw [List.append_eq_nil_iff,indexed _ _ _ (plan.rule_ok through trace),
    indexed _ _ _ (plan.event_ok through)]
  constructor
  · rintro ⟨rs,cs⟩
    exact (plan.accepts_iff through trace).mpr ⟨rs,fun c hc =>
      ⟨(cs c hc).1,(cs c hc).2.2⟩⟩
  · intro h
    obtain ⟨rs,cs⟩ := (plan.accepts_iff through trace).mp h
    exact ⟨rs,fun c hc => ⟨(cs c hc).1,plan.bound h c hc,(cs c hc).2⟩⟩

/-- Check an ongoing recording through the last fully observed tick.
Enforce caps immediately and minimum counts at the inclusive deadline. -/
def liveIssues (through : Nat) (trace : Timeline Nat (Cue E C I)) : List (CueIssue I) :=
  (plan.rules.zipIdx.flatMap fun (r,i) => plan.liveRuleIssues through trace r i) ++
  (trace.zipIdx.flatMap fun (c,i) => plan.eventIssues through c i)

def LiveRule (through : Nat) (trace : Timeline Nat (Cue E C I)) (r : CueRule E C I) : Prop :=
  (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧
    (r.variants = [] → r.count.first = 0) ∧
    trace.countP r.accepts ≤ r.count.last ∧
    (r.trigger.atTime + r.delay.last ≤ through → r.count.first ≤ trace.countP r.accepts)

private theorem liveRule_ok (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) :
    plan.liveRuleIssues through trace r i = [] ↔ plan.LiveRule through trace r := by
  unfold liveRuleIssues checkLiveRule LiveRule
  split
  · rw [← ruleIssues,rule_ok,CueRule.satisfied_iff]
    have zero (empty : r.variants = []) : trace.countP r.accepts = 0 :=
      List.countP_eq_zero.mpr (by simp [CueRule.accepts,empty])
    grind
  · unfold variantIssues
    simp only [List.append_eq_nil_iff,List.filterMap_eq_nil_iff,List.mem_eraseDups,
      Option.map_eq_none_iff]
    split <;> split <;> simp <;> grind

theorem liveIssues_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.liveIssues through trace = [] ↔
      (∀ r ∈ plan.rules, plan.LiveRule through trace r) ∧
      ∀ c ∈ trace, c.atTime ≤ through ∧ plan.catalog.issue c.event.asset c.event.channel = none ∧
        ∃ r ∈ plan.rules, r.accepts c := by
  unfold liveIssues
  rw [List.append_eq_nil_iff,indexed _ _ _ (plan.liveRule_ok through trace),
    indexed _ _ _ (plan.event_ok through)]

theorem liveIssues_closed {through : Nat}
    (closed : ∀ r ∈ plan.rules, r.trigger.atTime + r.delay.last ≤ through)
    (trace : Timeline Nat (Cue E C I)) :
    plan.liveIssues through trace = plan.issues through trace := by
  unfold liveIssues issues
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨r,i⟩ mem
  have hr : r ∈ plan.rules := by
    simpa using List.mem_map_of_mem (f := Prod.fst) mem
  simp [liveRuleIssues,checkLiveRule,ruleIssues,closed r hr]

end CuePlan
end Gamelib
