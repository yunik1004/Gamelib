import Gamelib.Presentation.Attribution.Eligibility
import Gamelib.Verification.Assignment.Optimization.Counts
import Gamelib.Verification.Assignment.Picks

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Count assignments by rule index, including rules with no eligible outputs. -/
def causeQuotas : List (Assignment.CountRule (E × Nat)) :=
  plan.rules.zipIdx.map fun (r,i) => ⟨fun x => x.2 == i,r.count⟩

/-- Each output gets one eligible owner. All rule windows must have closed. -/
def Explains (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (xs : List (E × Nat)) : Prop :=
  plan.assignmentIssues through [] = [] ∧
  Assignment.Picks (trace.map (plan.causeChoices through)) xs ∧
  ∀ r ∈ plan.causeQuotas, r.accepts xs

instance instDecidableExplains (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (xs : List (E × Nat)) : Decidable (plan.Explains through trace xs) := by
  unfold Explains
  infer_instance

theorem Explains.output {plan : CuePlan E C I} {through : Nat}
    {trace : Timeline Nat (Cue (Option E) C I)} {xs : List (E × Nat)}
    (ok : plan.Explains through trace xs) {i j : Nat} {cause : E}
    (chosen : xs[i]? = some (cause,j)) :
    ∃ c r, trace[i]? = some c ∧ plan.rules[j]? = some r ∧
      r.trigger.event = cause ∧ (c.event.cause = none ∨ c.event.cause = some cause) ∧
      r.accepts ⟨c.atTime,cause,c.event.channel,c.event.asset⟩ := by
  obtain ⟨row,h,mem⟩ := ok.2.1.at_index chosen
  rw [List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨c,atC,rfl⟩ := h
  obtain ⟨r,pos,ok⟩ := plan.rule_of_mem_causeChoices mem
  exact ⟨c,r,atC,pos,ok⟩

theorem Explains.count {plan : CuePlan E C I} {through : Nat}
    {trace : Timeline Nat (Cue (Option E) C I)} {xs : List (E × Nat)}
    (ok : plan.Explains through trace xs) {j : Nat} {r : CueRule E C I}
    (atR : plan.rules[j]? = some r) :
    r.count.contains (xs.countP fun x => x.2 == j) := by
  have mem : (r,j) ∈ plan.rules.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atR
  have h := ok.2.2 _ (List.mem_map_of_mem (f := fun (rule,i) =>
    (⟨fun x => x.2 == i,rule.count⟩ : Assignment.CountRule (E × Nat))) mem)
  exact of_decide_eq_true h

end Gamelib.CuePlan
