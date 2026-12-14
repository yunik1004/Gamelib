import Std.Data.HashMap
import Gamelib.Core.Pareto
import Gamelib.Verification.CostRoute

namespace Gamelib

structure Tradeoff (A : Type) where
  price : Nat
  usage : Nat
  path : List A
  deriving Repr, DecidableEq

inductive Tradeoffs (A : Type) where
  | complete (plans : List (Tradeoff A))
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Tradeoff
variable {A : Type}

def covers (x : Tradeoff A) (price usage : Nat) := x.price ≤ price && x.usage ≤ usage

def dominates (x y : Tradeoff A) := x.covers y.price y.usage

/-- Reuse one frontier for several inclusive usage budgets. -/
def bestWithin (plans : List (Tradeoff A)) (budget : Nat) :=
  (plans.filter fun p => p.usage ≤ budget).minOn? Tradeoff.price

end Tradeoff

namespace System
variable {S A E : Type} (m : System S A E)
    (cost spend : S → A → Change S E → Nat) (actions : List A) (goal : S → Bool)

/-- Joint coverage includes every finite replay, regardless of its length. -/
def CoversRoutes (plans : List (Tradeoff A)) : Prop :=
  ∀ path price usage, m.Priced cost actions goal path price →
    m.Priced spend actions goal path usage →
    ∃ p ∈ plans, p.price ≤ price ∧ p.usage ≤ usage

def FrontierSpec (plans : List (Tradeoff A)) : Prop :=
  (∀ p ∈ plans, m.Priced cost actions goal p.path p.price ∧
    m.Priced spend actions goal p.path p.usage) ∧
  m.CoversRoutes cost spend actions goal plans ∧
  plans.Pairwise (fun x y => ¬x.dominates y ∧ ¬y.dominates x)

/-- Exactly the attainable pairs for which no path improves either measure
without worsening the other appear in a complete frontier. -/
theorem FrontierSpec.pair_iff {plans : List (Tradeoff A)}
    (ok : m.FrontierSpec cost spend actions goal plans) (price usage : Nat) :
    (∃ p ∈ plans, p.price = price ∧ p.usage = usage) ↔
      (∃ path, m.Priced cost actions goal path price ∧ m.Priced spend actions goal path usage) ∧
      ∀ path d u, m.Priced cost actions goal path d → m.Priced spend actions goal path u →
        d ≤ price → u ≤ usage → d = price ∧ u = usage := by
  constructor
  · rintro ⟨p,mem,rfl,rfl⟩
    refine ⟨⟨p.path,ok.1 p mem⟩,?_⟩
    intro path d u paid spent le fits
    obtain ⟨q,inPlans,low,fast⟩ := ok.2.1 path d u paid spent
    have eq := Pareto.eq_of_pairwise Tradeoff.dominates ok.2.2 inPlans mem
      (by simp [Tradeoff.dominates,Tradeoff.covers]; omega)
    subst q
    omega
  · rintro ⟨⟨path,paid,spent⟩,best⟩
    obtain ⟨p,mem,low,fast⟩ := ok.2.1 path price usage paid spent
    obtain ⟨a,b⟩ := ok.1 p mem
    exact ⟨p,mem,best p.path p.price p.usage a b low fast⟩

theorem FrontierSpec.bestWithin {plans : List (Tradeoff A)}
    (ok : m.FrontierSpec cost spend actions goal plans) (budget : Nat) :
    match Tradeoff.bestWithin plans budget with
    | none => ∀ path n, ¬m.Within cost spend budget actions goal path n
    | some p => p ∈ plans ∧ m.Within cost spend budget actions goal p.path p.price ∧
        ∀ path n, m.Within cost spend budget actions goal path n → p.price ≤ n := by
  have covers (path : List A) (n : Nat) (hit : m.Within cost spend budget actions goal path n) :
      ∃ q ∈ plans.filter (fun p => p.usage ≤ budget), q.price ≤ n := by
    obtain ⟨paid,u,usage,le⟩ := hit
    obtain ⟨q,mq,low,fits⟩ := ok.2.1 path n u paid usage
    exact ⟨q,List.mem_filter.mpr ⟨mq,by simp; omega⟩,low⟩
  rw [Tradeoff.bestWithin,List.minOn?_eq_ite]
  by_cases ne : plans.filter (fun p => p.usage ≤ budget) ≠ []
  · rw [dite_eq_left ne]
    obtain ⟨mem,le⟩ := List.mem_filter.mp (List.minOn_mem (f := Tradeoff.price) (h := ne))
    obtain ⟨paid,used⟩ := ok.1 _ mem
    refine ⟨mem,⟨paid,_,used,of_decide_eq_true le⟩,?_⟩
    intro path n hit
    obtain ⟨q,mq,low⟩ := covers path n hit
    exact Nat.le_trans (List.apply_minOn_le_of_mem (f := Tradeoff.price) mq) low
  · rw [dite_eq_right ne]
    intro path n hit
    obtain ⟨q,mq,_⟩ := covers path n hit
    exact ne (List.ne_nil_of_mem mq)

variable [DecidableEq S] [Hashable S]

private abbrev Labels (S A : Type) [DecidableEq S] [Hashable S] :=
  Std.HashMap S (List (Tradeoff A))

private def covered (labels : Labels S A) (s : S) (p u : Nat) :=
  (labels.getD s []).any fun x => x.covers p u

-- A label is a lower bound for a path to its state. Only returned plans need replay.
private def closedLabels (labels : Labels S A) (plans : List (Tradeoff A)) :=
  covered labels m.initial 0 0 &&
  labels.toList.all fun (s,xs) => xs.all fun x =>
    (plans.any fun p => p.dominates x) ||
      (!goal s && actions.all fun a => (m.step s a).all fun c =>
        covered labels c.state (x.price + cost s a c) (x.usage + spend s a c))

private theorem label_run {labels : Labels S A} {plans : List (Tradeoff A)}
    (checked : m.closedLabels cost spend actions goal labels plans)
    {s t v : S} {paid used price usage : Nat} (start : covered labels s paid used)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    (run : m.pricedFrom cost s paid path = some (t,price))
    (resource : m.pricedFrom spend s used path = some (v,usage)) (yes : goal t) :
    ∃ p ∈ plans, p.price ≤ price ∧ p.usage ≤ usage := by
  obtain ⟨x,mem,le⟩ := List.any_eq_true.mp start
  simp only [Tradeoff.covers,Bool.and_eq_true,decide_eq_true_eq] at le
  rw [Std.HashMap.getD_eq_getD_getElem?] at mem
  cases h : labels[s]? with
  | none => simp [h] at mem
  | some xs =>
    rw [h] at mem
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (s,xs)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    have check := List.all_eq_true.mp row x mem
    rcases Bool.or_eq_true_iff.mp check with done | more
    · obtain ⟨p,mp,hp⟩ := List.any_eq_true.mp done
      have := m.priced_mono cost run
      have := m.priced_mono spend resource
      simp [Tradeoff.dominates,Tradeoff.covers] at hp
      exact ⟨p,mp,by omega,by omega⟩
    obtain ⟨notGoal,edges⟩ := Bool.and_eq_true_iff.mp more
    cases path with
    | nil => simp [pricedFrom] at run; grind
    | cons a rest =>
      have edge := List.all_eq_true.mp edges a (allowed a (by simp))
      cases hs : m.step s a with
      | none => simp [pricedFrom,hs] at run
      | some c =>
        simp [pricedFrom,hs] at run resource
        simp [hs,covered] at edge
        obtain ⟨y,m,hy⟩ := edge
        simp [Tradeoff.covers] at hy
        exact label_run checked (List.any_eq_true.mpr ⟨y,m,by simp [Tradeoff.covers]; omega⟩)
          (fun b mb => allowed b (by simp [mb])) run resource yes

-- Queue entries share reversed path tails. Discard entries superseded before expansion.
private def exploreLabels (limit : Nat) : Option (Labels S A × List (Tradeoff A)) := Id.run do
  let initial : Tradeoff A := ⟨0,0,[]⟩
  let mut labels : Labels S A := (∅ : Labels S A).insert m.initial [initial]
  if goal m.initial then return some (labels,[initial])
  let mut queue := #[(m.initial,initial)]
  let mut expanded := 0
  let mut plans : Array (Tradeoff A) := #[]
  for i in [:1 + limit * actions.length] do
    let some (s,x) := queue[i]? | break
    unless (labels.getD s []).any (fun y => y.price == x.price && y.usage == x.usage) do
      continue
    -- Every extension adds nonnegative costs. An existing goal can cover
    -- the entire branch even when the world never repeats a state.
    if plans.any (·.dominates x) then continue
    if expanded == limit then return none
    expanded := expanded + 1
    for a in actions do
      let some c := m.step s a | continue
      let candidate : Tradeoff A :=
        ⟨x.price + cost s a c, x.usage + spend s a c, a :: x.path⟩
      let old := labels.getD c.state []
      if old.any (·.dominates candidate) then continue
      labels := labels.insert c.state (candidate :: old.filter fun y => !candidate.dominates y)
      if goal c.state then
        plans := plans.push {candidate with path := candidate.path.reverse}
      else
        queue := queue.push (c.state,candidate)
  return some (labels,plans.toList)

variable [DecidableEq A]

private def validPlan (p : Tradeoff A) :=
  p.path.all actions.contains &&
  (m.pricedFrom cost m.initial 0 p.path).any (fun x => goal x.1 && x.2 == p.price) &&
  (m.pricedFrom spend m.initial 0 p.path).any (fun x => goal x.1 && x.2 == p.usage)

omit [DecidableEq S] [Hashable S] in
private theorem validPlan_sound (p : Tradeoff A) (h : m.validPlan cost spend actions goal p) :
    m.Priced cost actions goal p.path p.price ∧ m.Priced spend actions goal p.path p.usage := by
  simp only [validPlan,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Option.any_eq_true,beq_iff_eq] at h
  obtain ⟨⟨allowed,⟨⟨s,n⟩,run,yes,eq⟩⟩,⟨⟨t,u⟩,spent,hit,same⟩⟩ := h
  exact ⟨⟨allowed,s,by rw [run,← eq],yes⟩,allowed,t,by rw [spent,← same],hit⟩

/-- Return one replay per incomparable pair. The limit counts non-goal
state and cost pairs expanded, including any later superseded. -/
def tradeoffs (limit : Nat) : Tradeoffs A :=
  match m.exploreLabels cost spend actions goal limit with
  | none => .cutoff
  | some (labels,candidates) =>
    let plans := Pareto.frontier Tradeoff.dominates candidates
    if plans.all (m.validPlan cost spend actions goal) &&
        m.closedLabels cost spend actions goal labels plans then .complete plans
    else .invalidCertificate

theorem tradeoffs_sound {limit : Nat} {plans : List (Tradeoff A)}
    (hit : m.tradeoffs cost spend actions goal limit = .complete plans) :
    m.FrontierSpec cost spend actions goal plans := by
  unfold tradeoffs at hit
  split at hit
  · contradiction
  · rename_i labels candidates _
    dsimp only at hit
    split at hit
    · rename_i ok
      cases hit
      obtain ⟨valid,closed⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨fun p h => m.validPlan_sound cost spend actions goal p (List.all_eq_true.mp valid p h),
        ?_,Pareto.pairwise _ _⟩
      rintro path price usage ⟨allowed,t,run,yes⟩ ⟨_,v,res,_⟩
      exact m.label_run cost spend actions goal closed (Bool.and_eq_true_iff.mp closed).1
        allowed run res yes
    · contradiction

end System
end Gamelib
