import Gamelib.Core.Foundation
import Gamelib.Core.History
import Gamelib.Core.Threshold
import Gamelib.Time.Acquisition
import Gamelib.Time.CycleIntersection
import Gamelib.Time.Tracks

namespace Gamelib

/-- A cut test with an explicit list of ticks after which success may reset.
Between resets, a later cut preserves success. -/
structure TransitionRule where
  test : Nat → Bool
  breaks : List Nat
  mono : ∀ a b, a ≤ b → (∀ n ∈ breaks, n < a ↔ n < b) → test a → test b

namespace TransitionRule

/-- Allow a transition in any listed half-open window. -/
def during (allowed : List Window) : TransitionRule where
  test t := allowed.any (·.active t)
  breaks := allowed.map (fun w => w.stop-1)
  mono := by
    intro a b le stable ok
    obtain ⟨w,mem,on⟩ := List.any_eq_true.mp ok
    have same := stable _ (List.mem_map.mpr ⟨w,mem,rfl⟩)
    apply List.any_eq_true.mpr
    refine ⟨w,mem,?_⟩
    simp [Window.active] at on ⊢
    omega

theorem during_iff (allowed : List Window) (t : Nat) :
    (during allowed).test t ↔ ∃ w ∈ allowed, w.start ≤ t ∧ t < w.stop := by
  simp [during,Window.active]

/-- Require every rule at the same cut. Rules can use different resource
types, prices and rolling widths, with a common tick unit. -/
def all (rules : List TransitionRule) : TransitionRule where
  test t := rules.all (fun r => r.test t)
  breaks := rules.flatMap TransitionRule.breaks
  mono := by
    intro a b le stable ok
    apply List.all_eq_true.mpr
    intro r mem
    exact r.mono a b le (fun n hn => stable n (List.mem_flatMap.mpr ⟨r,mem,hn⟩))
      (List.all_eq_true.mp ok r mem)

theorem all_iff (rules : List TransitionRule) (t : Nat) :
    (all rules).test t ↔ ∀ r ∈ rules, r.test t := List.all_eq_true

/-- Search an inclusive range. An empty range has no solution. -/
def earliest? (rule : TransitionRule) (lo hi : Nat) :=
  Threshold.firstBetween? rule.test lo hi rule.breaks

theorem earliest_spec (rule : TransitionRule) (lo hi : Nat) :
    match rule.earliest? lo hi with
    | none => ∀ k, lo ≤ k → k ≤ hi → ¬ rule.test k
    | some n => lo ≤ n ∧ n ≤ hi ∧ rule.test n ∧
        ∀ k, lo ≤ k → k ≤ hi → rule.test k → n ≤ k :=
  Threshold.firstBetween_spec rule.test (fun n => rule.test n) (fun _ => Iff.rfl)
    lo hi rule.breaks (fun a b _ le _ => rule.mono a b le)

variable (rule : TransitionRule)

private theorem due_le (c : Cycle) {i j : Nat} (le : i ≤ j) : c.due i ≤ c.due j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

/-- Interpret the input as a zero-based occurrence index. The original rule
still evaluates absolute ticks, including any delay tolerance it contains. -/
def onCycle (c : Cycle) : TransitionRule where
  test i := rule.test (c.due i)
  breaks := rule.breaks.map fun t => c.count t - 1
  mono := by
    intro i j le stable
    apply rule.mono _ _ (due_le c le)
    intro t mem
    have same := stable _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
    have x := c.lt_count i t
    have y := c.lt_count j t
    omega

/-- Earliest passing occurrence in the inclusive tick range. Return its
absolute tick. Division skips occurrences before the range. -/
def earliestOn? (c : Cycle) (lo hi : Nat) : Option Nat :=
  if c.before lo < c.count hi then
    ((rule.onCycle c).earliest? (c.before lo) (c.count hi - 1)).map c.due
  else none

theorem earliestOn_spec (c : Cycle) (lo hi : Nat) :
    match rule.earliestOn? c lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → c.Occurs t → ¬ rule.test t
    | some t => lo ≤ t ∧ t ≤ hi ∧ c.Occurs t ∧ rule.test t ∧
        ∀ u, lo ≤ u → u ≤ hi → c.Occurs u → rule.test u → t ≤ u := by
  unfold earliestOn?
  by_cases nonempty : c.before lo < c.count hi
  · rw [ite_eq_left nonempty]
    have spec := (rule.onCycle c).earliest_spec (c.before lo) (c.count hi - 1)
    cases eq : (rule.onCycle c).earliest? (c.before lo) (c.count hi - 1) <;> rw [eq] at spec
    · intro t a b occ
      obtain ⟨i,rfl⟩ := (c.occurs_iff t).mp occ
      have := c.lt_before i lo
      have := (c.lt_count i hi).mpr b
      exact spec i (by omega) (by omega)
    · rename_i i
      obtain ⟨a,b,pass,first⟩ := spec
      have := c.lt_before i lo
      refine ⟨by omega,(c.lt_count i hi).mp (by omega),(c.occurs_iff _).mpr ⟨i,rfl⟩,pass,?_⟩
      intro u l h occ ok
      obtain ⟨j,rfl⟩ := (c.occurs_iff u).mp occ
      have := c.lt_before j lo
      have := (c.lt_count j hi).mpr h
      exact due_le c (first j (by omega) (by omega) ok)
  · rw [ite_eq_right nonempty]
    intro t a b occ
    obtain ⟨i,rfl⟩ := (c.occurs_iff t).mp occ
    have := c.lt_before i lo
    have := (c.lt_count i hi).mpr b
    omega

/-- Require every cycle to fire at the cut. An empty list allows every tick. -/
def earliestAligned? (cycles : List Cycle) (lo hi : Nat) :=
  (Cycle.common cycles).bind fun c => rule.earliestOn? c lo hi

theorem earliestAligned_spec (cycles : List Cycle) (lo hi : Nat) :
    match rule.earliestAligned? cycles lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → (∀ c ∈ cycles, c.Occurs t) → ¬ rule.test t
    | some t => lo ≤ t ∧ t ≤ hi ∧ (∀ c ∈ cycles, c.Occurs t) ∧ rule.test t ∧
        ∀ u, lo ≤ u → u ≤ hi → (∀ c ∈ cycles, c.Occurs u) → rule.test u → t ≤ u := by
  unfold earliestAligned?
  cases eq : Cycle.common cycles with
  | none =>
    intro t _ _ ok
    have h := (Cycle.common_spec cycles t).mpr ok
    simp [eq] at h
  | some c =>
    have same (t : Nat) : (∀ d ∈ cycles, d.Occurs t) ↔ c.Occurs t := by
      rw [← Cycle.common_spec,eq]
      simp
    rw [Option.bind_some]
    have spec := rule.earliestOn_spec c lo hi
    cases hit : rule.earliestOn? c lo hi <;> rw [hit] at spec <;> simpa only [same] using spec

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

structure Plan where
  request : Nat
  cut : Nat
  deriving Repr, DecidableEq, BEq

variable (cycles : List Cycle) (lo hi : Nat)

/-- The inclusive range and recurring events constrain the actual cut.
The request can precede the range. -/
def ValidPlan (p : Plan) : Prop :=
  lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
  request.test p.request ∧ p.request + lead.first ≤ p.cut ∧ p.cut ≤ p.request + lead.last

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

/-- One request and one cut work for every possible preparation duration.
The result may wait up to `hold` ticks after it becomes ready. -/
def Buffered (hold : Nat) (p : Plan) : Prop :=
  lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
  request.test p.request ∧ ∀ d, duration.contains d →
    p.request + d ≤ p.cut ∧ p.cut ≤ p.request + d + hold

theorem buffered_iff (hold : Nat) (p : Plan) :
    request.Buffered cut duration cycles lo hi hold p ↔
      lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
      request.test p.request ∧ p.request + duration.last ≤ p.cut ∧
      p.cut ≤ p.request + duration.first + hold := by
  unfold Buffered
  have ord := duration.ordered
  simp only [Interval.contains]
  constructor
  · rintro ⟨a,b,on,ok,pass,ready⟩
    exact ⟨a,b,on,ok,pass,(ready duration.last ⟨ord,Nat.le_refl _⟩).1,
      (ready duration.first ⟨Nat.le_refl _,ord⟩).2⟩
  · rintro ⟨a,b,on,ok,pass,early,late⟩
    exact ⟨a,b,on,ok,pass,fun d h => by omega⟩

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

/-- Wait after preparation completes. For a valid buffered plan the completion
time never exceeds the cut. -/
def Plan.waitAfter (p : Plan) (elapsed : Nat) := p.cut - (p.request + elapsed)

section
variable {request cut duration cycles lo hi}
theorem Buffered.waitAfter {hold : Nat} {p : Plan}
    (valid : request.Buffered cut duration cycles lo hi hold p) {elapsed : Nat}
    (inside : duration.contains elapsed) :
    p.request + elapsed + p.waitAfter elapsed = p.cut ∧ p.waitAfter elapsed ≤ hold := by
  obtain ⟨_,_,_,_,_,ready⟩ := valid
  have := ready elapsed inside
  unfold Plan.waitAfter
  omega

/-- A feasible plan remains feasible when its allowance equals the wait
after the shortest preparation. -/
theorem Buffered.tighten {hold : Nat} {p : Plan}
    (valid : request.Buffered cut duration cycles lo hi hold p) :
    request.Buffered cut duration cycles lo hi (p.waitAfter duration.first) p := by
  rw [buffered_iff] at valid ⊢
  obtain ⟨low,high,on,pass,ready,early,_⟩ := valid
  exact ⟨low,high,on,pass,ready,early,by unfold Plan.waitAfter; omega⟩

end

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

private def failures :=
  (rule.breaks.map (·+1)).filter fun t => !rule.test t

private theorem mem_failures (t : Nat) :
    t ∈ rule.failures ↔ (∃ n ∈ rule.breaks, n+1 = t) ∧ ¬ rule.test t := by
  simp [failures,List.mem_map]

private theorem failure_before {start t : Nat} (le : start ≤ t) (bad : ¬ rule.test t) :
    ∃ u, (u = start ∨ u ∈ rule.failures) ∧ start ≤ u ∧ u ≤ t ∧ ¬ rule.test u := by
  let cuts := start :: rule.breaks.map (·+1)
  obtain ⟨u,mem,ut,same⟩ := boundaryRepresentative cuts t ⟨start,by simp [cuts],le⟩
  have fail : ¬ rule.test u := by
    intro ok
    apply bad
    apply rule.mono u t ut _ ok
    intro n hn
    have rel := same (n+1) (by simp [cuts,hn])
    omega
  refine ⟨u,?_,(same start (by simp [cuts])).mp le,ut,fail⟩
  rcases List.mem_cons.mp mem with eq|hit
  · exact .inl eq
  · exact .inr ((rule.mem_failures u).mpr ⟨List.mem_map.mp hit,fail⟩)

/-- First failing tick at or after `start`. A passing rule can first fail
only immediately after one of its breaks. -/
def firstFailure? (start : Nat) :=
  if rule.test start then (rule.failures.filter (start < ·)).min? else some start

theorem firstFailure_spec (start : Nat) :
    match rule.firstFailure? start with
    | none => ∀ t, start ≤ t → rule.test t
    | some u => start ≤ u ∧ ¬ rule.test u ∧ ∀ t, start ≤ t → ¬ rule.test t → u ≤ t := by
  unfold firstFailure?
  by_cases ok : rule.test start
  · rw [ite_eq_left ok]
    have witness : ∀ t, start ≤ t → ¬ rule.test t →
        ∃ u ∈ rule.failures.filter (start < ·), u ≤ t := by
      intro t le bad
      obtain ⟨u,mem,lo,hi,fail⟩ := rule.failure_before le bad
      have ne : u ≠ start := by rintro rfl; contradiction
      exact ⟨u,List.mem_filter.mpr ⟨mem.resolve_left ne,decide_eq_true (by omega)⟩,hi⟩
    cases eq : (rule.failures.filter (start < ·)).min? with
    | none =>
      intro t le
      apply Classical.byContradiction
      intro bad
      obtain ⟨u,mem,_⟩ := witness t le bad
      rw [List.min?_eq_none_iff.mp eq] at mem
      contradiction
    | some u =>
      obtain ⟨mem,first⟩ := List.min?_eq_some_iff.mp eq
      obtain ⟨hit,lt⟩ := List.mem_filter.mp mem
      refine ⟨Nat.le_of_lt (of_decide_eq_true lt),((rule.mem_failures _).mp hit).2,?_⟩
      intro t le bad
      obtain ⟨k,h,kt⟩ := witness t le bad
      exact Nat.le_trans (first _ h) kt
  · rw [ite_eq_right ok]
    exact ⟨Nat.le_refl _,ok,fun _ le _ => le⟩

private def safe (resets : List Nat) (delay start : Nat) :=
  rule.test start && resets.all (fun u => u ≤ start || start + delay < u)

private theorem safe_iff (delay start : Nat) :
    rule.safe rule.failures delay start ↔ ∀ t, start ≤ t → t ≤ start+delay → rule.test t := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,rest⟩ t lo hi
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,mem,le,ut,fail⟩ := rule.failure_before lo bad
    have ne : u ≠ start := by rintro rfl; contradiction
    have := rest u (mem.resolve_left ne)
    omega
  · intro all
    refine ⟨all start (Nat.le_refl _) (by omega),?_⟩
    intro u mem
    have := ((rule.mem_failures u).mp mem).2
    by_cases h : u ≤ start ∨ start+delay < u
    · exact h
    · exact (this (all u (by omega) (by omega))).elim

/-- Require every actual cut from the requested tick through `delay` ticks
later to pass. The search bounds on this rule constrain the requested tick. -/
def tolerate (delay : Nat) : TransitionRule :=
  { test := rule.safe rule.failures delay
    breaks := rule.breaks.map (· - delay)
    mono := by
      intro a b le stable ok
      apply (rule.safe_iff delay b).mpr
      have pass := (rule.safe_iff delay a).mp ok
      intro t bt hi
      by_cases inside : t ≤ a+delay
      · exact pass t (by omega) inside
      apply rule.mono (a+delay) t (by omega) _ (pass _ (by omega) (Nat.le_refl _))
      intro n mem
      have := stable _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
      omega }

theorem tolerate_iff (delay start : Nat) :
    (rule.tolerate delay).test start ↔ ∀ t, start ≤ t → t ≤ start+delay → rule.test t :=
  rule.safe_iff delay start

-- Evaluate the rule at reset ticks once across the entire search for a length.
private def candidate (lo hi : Nat) : Nat → Option Nat :=
  let resets := rule.failures
  fun slack =>
    let delay := hi-lo-slack
    Threshold.firstBetween? (rule.safe resets delay) lo (hi-delay)
      (rule.breaks.map (· - delay))

private def Covers (lo hi slack start : Nat) :=
  lo ≤ start ∧ start+(hi-lo-slack) ≤ hi ∧
    ∀ t, start ≤ t → t ≤ start+(hi-lo-slack) → rule.test t

private theorem candidate_spec (lo hi slack : Nat) :
    match rule.candidate lo hi slack with
    | none => ∀ s, ¬ rule.Covers lo hi slack s
    | some s => rule.Covers lo hi slack s ∧ ∀ u, rule.Covers lo hi slack u → s ≤ u := by
  let delay := hi-lo-slack
  have spec := (rule.tolerate delay).earliest_spec lo (hi-delay)
  rw [show rule.candidate lo hi slack = (rule.tolerate delay).earliest? lo (hi-delay) from rfl]
  cases eq : (rule.tolerate delay).earliest? lo (hi-delay) <;> rw [eq] at spec
  · rintro s ⟨l,r,ok⟩
    exact spec s l (by unfold delay; omega) ((rule.tolerate_iff ..).mpr ok)
  · obtain ⟨a,b,ok,first⟩ := spec
    refine ⟨⟨a,by unfold delay at b; omega,(rule.tolerate_iff ..).mp ok⟩,?_⟩
    rintro u ⟨l,r,pass⟩
    exact first u l (by unfold delay; omega) ((rule.tolerate_iff ..).mpr pass)

/-- Longest consecutive run of passing ticks in the inclusive range.
Return a half-open window, choosing the earliest start among ties. -/
def longestWindow? (lo hi : Nat) : Option Window :=
  (Threshold.findWith? (rule.candidate lo hi) (hi-lo)).map fun (slack,s) =>
    ⟨s,s+(hi-lo-slack)+1,by omega⟩

theorem longestWindow_spec (lo hi : Nat) :
    match rule.longestWindow? lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → ¬ rule.test t
    | some w =>
      lo ≤ w.start ∧ w.stop ≤ hi+1 ∧ (∀ t, w.active t → rule.test t) ∧
      ∀ v : Window, lo ≤ v.start → v.stop ≤ hi+1 → (∀ t, v.active t → rule.test t) →
        v.stop-v.start ≤ w.stop-w.start ∧
        (v.stop-v.start = w.stop-w.start → w.start ≤ v.start) := by
  let P := fun n => ∃ s, rule.Covers lo hi n s
  have check : ∀ n, (rule.candidate lo hi n).isSome ↔ P n := by
    intro n
    have h := rule.candidate_spec lo hi n
    cases eq : rule.candidate lo hi n <;> rw [eq] at h
    · exact iff_of_false (by simp) (fun ⟨s,ok⟩ => h s ok)
    · exact iff_of_true rfl ⟨_,h.1⟩
  have spec := Threshold.findWith_spec P _ check (by
    rintro a b ⟨s,l,r,ok⟩ le
    exact ⟨s,l,by omega,fun t x y => ok t x (by omega)⟩) (hi-lo)
  unfold longestWindow?
  cases eq : Threshold.findWith? (rule.candidate lo hi) (hi-lo) with
  | none =>
    rw [eq] at spec
    intro t l r ok
    apply spec (hi-lo) (Nat.le_refl _)
    exact ⟨t,l,by omega,fun u tu ut => by rwa [show u = t by omega]⟩
  | some pair =>
    obtain ⟨n,s⟩ := pair
    rw [eq] at spec
    obtain ⟨hit,_,bound,least⟩ := spec
    have found := rule.candidate_spec lo hi n
    rw [hit] at found
    obtain ⟨⟨l,r,ok⟩,first⟩ := found
    simp only [Option.map_some,Window.active,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨l,by omega,fun t h => ok t h.1 (by omega),?_⟩
    intro v vl vr pass
    have ord := v.ordered
    have best := least (hi-lo-(v.stop-v.start-1))
      ⟨v.start,vl,by omega,fun t a b => pass t ⟨a,by omega⟩⟩
    refine ⟨by omega,?_⟩
    intro same
    exact first v.start ⟨vl,by omega,fun t a b => pass t ⟨a,by omega⟩⟩

end TransitionRule
end Gamelib

namespace Gamelib.LoadBudget

variable {I K : Type} [DecidableEq I] [DecidableEq K]
  (budget : LoadBudget I K) (scene incoming : List (Booking I K)) (pool : Capacity K)

/-- The outgoing schedule runs strictly before the cut. The incoming
schedule runs from its own tick zero, with all unexpired charges. -/
def FitsAt (cut : Nat) : Prop :=
  (∀ t < cut, pool.loadAt budget.owner (budget.windows scene) t ≤ pool.limit) ∧
  let next := budget.advance scene cut
  ∀ t, pool.loadAt next.owner (next.windows incoming) t ≤ pool.limit

private def breaks (over : List Window) :=
  0 :: (Capacity.boundaries budget.owner scene ++
    (budget.windows scene).map (fun b => b.slot.start) ++ over.map Window.start)

private def accepts (over : List Window) (cut : Nat) :=
  let next := budget.advance scene cut
  over.all (fun w => cut ≤ w.start) &&
    decide (pool.peak next.owner (next.windows incoming) ≤ pool.limit)

omit [DecidableEq K] in
private theorem before_iff (bs : List (Booking I K)) (owner : I) (cut : Nat) :
    (∀ w ∈ pool.overloadSpans owner bs, cut ≤ w.start) ↔
      ∀ t < cut, pool.loadAt owner bs t ≤ pool.limit := by
  constructor
  · intro ok t lt
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨w,mem,on⟩ := (pool.overloadSpans_iff owner bs t).mpr bad
    have := ok w mem
    simp [Window.active] at on
    omega
  · intro ok w mem
    by_cases h : cut ≤ w.start
    · exact h
    have high := (pool.overloadSpans_iff owner bs w.start).mp
      ⟨w,mem,by simp [Window.active,w.ordered]⟩
    exact (Nat.not_lt.mpr (ok _ (by omega)) high).elim

private theorem accepts_iff (cut : Nat) :
    budget.accepts scene incoming pool (pool.overloadSpans budget.owner (budget.windows scene))
      cut ↔ budget.FitsAt scene incoming pool cut := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,before_iff,FitsAt]
  exact and_congr_right fun _ =>
    ⟨fun h t => Nat.le_trans (pool.peak_spec _ _ t).1 h,fun h => h (pool.peakTime _ _)⟩

omit [DecidableEq K] in
private theorem later_le (owner : I) (bs : List (Booking I K)) (a b t : Nat)
    (le : a ≤ b) (stable : ∀ x ∈ bs, x.slot.start < a ↔ x.slot.start < b) :
    pool.loadAt owner (bs.filter (fun x => x.slot.start < b)) (b+t) ≤
    pool.loadAt owner (bs.filter (fun x => x.slot.start < a)) (a+t) := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    specialize ih fun y mem => stable y (List.mem_cons_of_mem _ mem)
    have := stable x (by simp)
    simp [Capacity.loadAt,Capacity.activeAt,Capacity.load,Window.active] at ih ⊢
    simp only [List.filter_cons]
    split <;> split <;> try simp only [List.map_cons,List.sum_cons]
    all_goals simp_all only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] <;> grind

private theorem later_prior (a b t : Nat) (le : a ≤ b)
    (stable : ∀ n ∈ budget.breaks scene (pool.overloadSpans budget.owner (budget.windows scene)),
      n < a ↔ n < b) :
    pool.loadAt budget.owner (budget.advance scene b).prior t ≤
      pool.loadAt budget.owner (budget.advance scene a).prior t := by
  have same := stable 0 (by simp [breaks])
  by_cases pos : 0 < a
  · rw [Capacity.loadAt,Capacity.loadAt,active_prior _ _ b t (by omega),active_prior _ _ a t pos]
    apply later_le pool budget.owner (budget.windows scene) a b t le
    intro x mem
    apply stable
    simp only [breaks,List.mem_cons,List.mem_append]
    exact .inr (.inl (.inr (List.mem_map.mpr ⟨x,mem,rfl⟩)))
  · rw [show a = b by omega]; exact Nat.le_refl _

private theorem fits_mono (a b : Nat) (le : a ≤ b)
    (stable : ∀ n ∈ budget.breaks scene (pool.overloadSpans budget.owner (budget.windows scene)),
      n < a ↔ n < b)
    (ok : budget.FitsAt scene incoming pool a) : budget.FitsAt scene incoming pool b := by
  constructor
  · rw [← before_iff]
    intro w mem
    have first := (before_iff pool _ _ a).mpr ok.1 w mem
    have same := stable w.start (by
      simp only [breaks,List.mem_cons,List.mem_append]
      exact .inr (.inr (List.mem_map.mpr ⟨w,mem,rfl⟩)))
    omega
  · intro next t
    dsimp only [next]
    have init : (budget.advance scene a).initial = (budget.advance scene b).initial := by
      rw [advance_initial,advance_initial]
      have same := stable 0 (by simp [breaks])
      by_cases pos : 0 < a
      · rw [Capacity.residentBefore,Capacity.residentBefore,ite_eq_right (by omega),
          ite_eq_right (by omega)]
        apply Capacity.activeAt_stable
        intro n mem
        have := stable n (by simp [breaks,mem])
        omega
      · rw [show a = b by omega]
    have own (n : Nat) : (budget.advance scene n).owner = budget.owner := by
      unfold advance; split <;> rfl
    have width (n : Nat) : (budget.advance scene n).width = budget.width := by
      unfold advance; split <;> rfl
    have prev := ok.2 t
    rw [load_windows,own,width,init] at prev
    rw [load_windows,own,width]
    exact Nat.le_trans (Nat.add_le_add_right (budget.later_prior scene pool a b t le stable) _) prev

/-- Compile a rolling budget for reuse alongside other transition rules. -/
def transitionRule : TransitionRule :=
  let over := pool.overloadSpans budget.owner (budget.windows scene)
  { test := budget.accepts scene incoming pool over
    breaks := budget.breaks scene over
    mono := fun a b le stable ok =>
      (budget.accepts_iff scene incoming pool b).mpr
        (budget.fits_mono scene incoming pool a b le stable
          ((budget.accepts_iff scene incoming pool a).mp ok)) }

theorem transitionRule_iff (cut : Nat) :
    (budget.transitionRule scene incoming pool).test cut ↔ budget.FitsAt scene incoming pool cut :=
  budget.accepts_iff scene incoming pool cut

/-- Earliest affordable transition in the inclusive range. Search each
interval of stable residency separately since new loads can reset feasibility. -/
def earliestTransition (lo hi : Nat) :=
  (budget.transitionRule scene incoming pool).earliest? lo hi

theorem earliestTransition_spec (lo hi : Nat) :
    match budget.earliestTransition scene incoming pool lo hi with
    | none => ∀ k, lo ≤ k → k ≤ hi → ¬ budget.FitsAt scene incoming pool k
    | some n => lo ≤ n ∧ n ≤ hi ∧ budget.FitsAt scene incoming pool n ∧
        ∀ k, lo ≤ k → k ≤ hi → budget.FitsAt scene incoming pool k → n ≤ k := by
  apply Threshold.firstBetween_spec _ _ (budget.accepts_iff scene incoming pool)
  exact fun a b _ le _ => budget.fits_mono scene incoming pool a b le

end Gamelib.LoadBudget
