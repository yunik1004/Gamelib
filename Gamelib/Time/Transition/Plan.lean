import Gamelib.Core.Foundation.Types
import Gamelib.Core.Threshold.Witness
import Gamelib.Time.Transition.Cycles
import Gamelib.Time.Transition.Timing

/-! Schedule requests and cuts with fixed or uncertain preparation times. -/

namespace Gamelib.TransitionRule

section Preparation

variable (request cut : TransitionRule) (lead : Interval Nat)

/-- Find the earliest request that can prepare a given cut. A singleton
lead interval specifies an exact preparation time. -/
def requestFor? (t : Nat) : Option Nat :=
  if lead.first ≤ t then
    if lead.first = lead.last then
      if request.test (t-lead.first) then some (t-lead.first) else none
    else request.earliest? (t-lead.last) (t-lead.first)
  else none

theorem requestFor_spec (t : Nat) :
    match request.requestFor? lead t with
    | none => ∀ r, request.test r → ¬ (r + lead.first ≤ t ∧ t ≤ r + lead.last)
    | some r => request.test r ∧ r + lead.first ≤ t ∧ t ≤ r + lead.last ∧
        ∀ s, request.test s → s + lead.first ≤ t → t ≤ s + lead.last → r ≤ s := by
  unfold requestFor?
  by_cases ready : lead.first ≤ t
  · rw [ite_eq_left ready]
    by_cases fixed : lead.first = lead.last
    · rw [ite_eq_left fixed]
      by_cases ok : request.test (t-lead.first)
      · rw [ite_eq_left ok]
        exact ⟨ok,by omega,by omega,fun _ _ _ _ => by omega⟩
      · rw [ite_eq_right ok]
        intro r pass bounds
        exact ok (by rwa [show t-lead.first = r by omega])
    · rw [ite_eq_right fixed]
      have spec := request.earliest_spec (t-lead.last) (t-lead.first)
      cases eq : request.earliest? (t-lead.last) (t-lead.first) <;> rw [eq] at spec
      · exact fun r pass bounds => spec r (by omega) (by omega) pass
      · obtain ⟨l,h,ok,first⟩ := spec
        exact ⟨ok,by omega,by omega,fun s pass _ _ => first s (by omega) (by omega) pass⟩
  · rw [ite_eq_right ready]
    intro r _ bounds
    omega

private theorem ready_iff (t : Nat) :
    (request.requestFor? lead t).isSome ↔
      ∃ r, request.test r ∧ r + lead.first ≤ t ∧ t ≤ r + lead.last := by
  have spec := request.requestFor_spec lead t
  cases eq : request.requestFor? lead t <;> rw [eq] at spec
  · exact iff_of_false (by simp) (fun ⟨r,ok,bounds⟩ => spec r ok bounds)
  · exact iff_of_true rfl ⟨_,spec.1,spec.2.1,spec.2.2.1⟩

/-- Convert a rule on request ticks to a rule on achievable cut ticks. -/
def withLead : TransitionRule where
  test t := (request.requestFor? lead t).isSome
  breaks := request.breaks.map (· + lead.last)
  mono := by
    intro a b le stable ok
    obtain ⟨r,pass,early,late⟩ := (request.ready_iff lead a).mp ok
    have ordered := lead.ordered
    apply (request.ready_iff lead b).mpr
    refine ⟨max r (b-lead.last),?_,by omega,by omega⟩
    apply request.mono _ _ (by omega) _ pass
    intro n mem
    have := stable _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
    omega

theorem withLead_iff (t : Nat) :
    (request.withLead lead).test t ↔
      ∃ r, request.test r ∧ r + lead.first ≤ t ∧ t ≤ r + lead.last :=
  request.ready_iff lead t

variable (cycles : List Cycle) (lo hi : Nat)

/-- Choose the earliest achievable aligned cut, then the earliest request for it. -/
def plan? : Option Plan :=
  ((all [cut,request.withLead lead]).earliestAligned? cycles lo hi).bind fun t =>
    (request.requestFor? lead t).map fun r => ⟨r,t⟩

theorem plan_spec :
    match plan? request cut lead cycles lo hi with
    | none => ∀ p, ¬ ValidPlan request cut lead cycles lo hi p
    | some p => ValidPlan request cut lead cycles lo hi p ∧
        ∀ q, ValidPlan request cut lead cycles lo hi q →
          p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request) := by
  let both := all [cut,request.withLead lead]
  have accepts (p : Plan) (valid : ValidPlan request cut lead cycles lo hi p) :
      both.test p.cut := by
    obtain ⟨_,_,_,on,ok,bounds⟩ := valid
    exact (all_iff ..).mpr (by
      rw [List.forall_mem_cons,List.forall_mem_singleton]
      exact ⟨on,(request.withLead_iff ..).mpr ⟨_,ok,bounds⟩⟩)
  have spec := both.earliestAligned_spec cycles lo hi
  unfold plan?
  cases eq : (all [cut,request.withLead lead]).earliestAligned? cycles lo hi with
  | none =>
    rw [show both.earliestAligned? cycles lo hi = none from eq] at spec
    exact fun p ok => spec _ ok.1 ok.2.1 ok.2.2.1 (accepts p ok)
  | some t =>
    rw [show both.earliestAligned? cycles lo hi = some t from eq] at spec
    obtain ⟨l,h,aligned,pass,first⟩ := spec
    unfold both at pass
    rw [all_iff,List.forall_mem_cons,List.forall_mem_singleton] at pass
    have ready : (request.requestFor? lead t).isSome := pass.2
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp ready
    have req := request.requestFor_spec lead t
    rw [hit] at req
    simp only [Option.bind_some,hit,Option.map_some]
    refine ⟨⟨l,h,aligned,pass.1,req.1,req.2.1,req.2.2.1⟩,?_⟩
    intro q ok
    refine ⟨first _ ok.1 ok.2.1 ok.2.2.1 (accepts q ok),?_⟩
    intro same
    obtain ⟨_,_,_,_,test,early,late⟩ := ok
    apply req.2.2.2 _ test <;> change t = q.cut at same <;> rwa [same]

end Preparation

section VariablePreparation

variable (request cut : TransitionRule) (duration : Interval Nat)
  (cycles : List Cycle) (lo hi : Nat)

/-- Earliest cut and then earliest request that tolerate the full range
of preparation times with the given waiting allowance. -/
def bufferedPlan? (hold : Nat) : Option Plan :=
  if h : duration.last ≤ duration.first + hold then
    request.plan? cut ⟨duration.last,duration.first + hold,h⟩ cycles lo hi
  else none

theorem bufferedPlan_spec (hold : Nat) :
    match request.bufferedPlan? cut duration cycles lo hi hold with
    | none => ∀ p, ¬ request.Buffered cut duration cycles lo hi hold p
    | some p => request.Buffered cut duration cycles lo hi hold p ∧
        ∀ q, request.Buffered cut duration cycles lo hi hold q →
          p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request) := by
  unfold bufferedPlan?
  by_cases h : duration.last ≤ duration.first + hold
  · rw [dite_eq_left h]
    let lead : Interval Nat := ⟨duration.last,duration.first + hold,h⟩
    have same (p : Plan) : request.Buffered cut duration cycles lo hi hold p ↔
        request.ValidPlan cut lead cycles lo hi p := by
      rw [buffered_iff]
      simp [ValidPlan,lead,Nat.add_assoc]
    have spec := request.plan_spec cut lead cycles lo hi
    cases eq : request.plan? cut lead cycles lo hi <;> rw [eq] at spec <;>
      simpa only [same] using spec
  · rw [dite_eq_right h]
    intro p ok
    rw [buffered_iff] at ok
    omega

/-- Least waiting allowance that works for every possible duration, paired
with the earliest plan at that allowance. -/
def minimumHold? : Option (Nat × Plan) :=
  Threshold.findWith? (request.bufferedPlan? cut duration cycles lo hi) hi

/-- Minimize the wait for a planner with an additional condition on the
request and cut. The condition must be independent of the wait allowance. -/
theorem minimumHoldFor_spec (accept : Plan → Prop) (run : Nat → Option Plan)
    (correct : ∀ n, match run n with
      | none => ∀ p, ¬ (accept p ∧ request.Buffered cut duration cycles lo hi n p)
      | some p => (accept p ∧ request.Buffered cut duration cycles lo hi n p) ∧
          ∀ q, (accept q ∧ request.Buffered cut duration cycles lo hi n q) →
            p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) :
    let valid := fun n p => accept p ∧ request.Buffered cut duration cycles lo hi n p
    match Threshold.findWith? run hi with
    | none => ∀ n p, ¬ valid n p
    | some (n,p) => valid n p ∧ ∀ k q, valid k q →
        n ≤ k ∧ (n = k → p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) := by
  let valid := fun n p => accept p ∧ request.Buffered cut duration cycles lo hi n p
  let P := fun n => ∃ p, valid n p
  have check : ∀ n, (run n).isSome ↔ P n := by
    intro n
    have h := correct n
    cases eq : run n <;> rw [eq] at h
    · exact iff_of_false (by simp) (fun ⟨p,ok⟩ => h p ok)
    · exact iff_of_true rfl ⟨_,h.1⟩
  have relax {a b p} (ok : valid a p) (le : a ≤ b ∨ hi ≤ b) : valid b p := by
    obtain ⟨eligible,ready⟩ := ok
    refine ⟨eligible,?_⟩
    rw [buffered_iff] at ready ⊢
    obtain ⟨low,high,on,pass,start,early,late⟩ := ready
    exact ⟨low,high,on,pass,start,early,by omega⟩
  have spec := Threshold.findWith_spec P run check (by
    rintro a b ⟨p,ok⟩ le
    exact ⟨p,relax ok (.inl le)⟩) hi
  cases eq : Threshold.findWith? run hi with
  | none =>
    rw [eq] at spec
    exact fun _ p ok => spec hi (Nat.le_refl _) ⟨p,relax ok (.inr (Nat.le_refl _))⟩
  | some pair =>
    obtain ⟨n,p⟩ := pair
    rw [eq] at spec
    obtain ⟨hit,_,_,least⟩ := spec
    have result := correct n
    rw [hit] at result
    exact ⟨result.1,fun k q ok =>
      ⟨least k ⟨q,ok⟩,fun same => result.2 q (same.symm ▸ ok)⟩⟩

theorem minimumHold_spec :
    match request.minimumHold? cut duration cycles lo hi with
    | none => ∀ hold p, ¬ request.Buffered cut duration cycles lo hi hold p
    | some (hold,p) => request.Buffered cut duration cycles lo hi hold p ∧
        ∀ other q, request.Buffered cut duration cycles lo hi other q →
          hold ≤ other ∧ (hold = other →
            p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) := by
  have correct := request.bufferedPlan_spec cut duration cycles lo hi
  simpa only [minimumHold?,true_and] using
    request.minimumHoldFor_spec cut duration cycles lo hi (fun _ => True)
      (request.bufferedPlan? cut duration cycles lo hi) (by simpa only [true_and] using correct)

/-- The shortest possible preparation uses the entire minimum allowance. -/
theorem minimumHold_exact {hold : Nat} {p : Plan}
    (hit : request.minimumHold? cut duration cycles lo hi = some (hold,p)) :
    p.waitAfter duration.first = hold := by
  have spec := request.minimumHold_spec cut duration cycles lo hi
  rw [hit] at spec
  obtain ⟨valid,least⟩ := spec
  apply Nat.le_antisymm (valid.waitAfter (elapsed := duration.first)
    ⟨Nat.le_refl _,duration.ordered⟩).2
  exact (least _ p valid.tighten).1

end VariablePreparation

end Gamelib.TransitionRule
