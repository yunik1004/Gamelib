import Std.Data.HashMap
import Gamelib.Core.Frontier
import Gamelib.Core.BudgetIndex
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

/-- Build once when many budgets share the same plans. -/
def index (plans : List (Tradeoff A)) : BudgetIndex (Tradeoff A) :=
  BudgetIndex.build price usage plans

@[simp] theorem lookup_index (plans : List (Tradeoff A)) (budget : Nat) :
    (index plans).lookup budget = bestWithin plans budget :=
  BudgetIndex.lookup_build price usage plans budget

end Tradeoff

namespace System
variable {S A E : Type} (m : System S A E)
    (cost spend : S → A → Change S E → Nat) (actions : List A) (choices : S → List A) (goal : S → Bool)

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

/-- Joint coverage includes every finite replay, regardless of its length. -/
def CoversRoutesBy (plans : List (Tradeoff A)) : Prop :=
  ∀ path price usage, m.PricedBy cost choices goal path price →
    m.PricedBy spend choices goal path usage →
    ∃ p ∈ plans, p.price ≤ price ∧ p.usage ≤ usage

def FrontierBySpec (plans : List (Tradeoff A)) : Prop :=
  (∀ p ∈ plans, m.PricedBy cost choices goal p.path p.price ∧
    m.PricedBy spend choices goal p.path p.usage) ∧
  m.CoversRoutesBy cost spend choices goal plans ∧
  plans.Pairwise (fun x y => ¬x.dominates y ∧ ¬y.dominates x)

/-- Exactly the attainable pairs for which no path improves either measure
without worsening the other appear in a complete frontier. -/
theorem FrontierBySpec.pair_iff {plans : List (Tradeoff A)}
    (ok : m.FrontierBySpec cost spend choices goal plans) (price usage : Nat) :
    (∃ p ∈ plans, p.price = price ∧ p.usage = usage) ↔
      (∃ path, m.PricedBy cost choices goal path price ∧ m.PricedBy spend choices goal path usage) ∧
      ∀ path d u, m.PricedBy cost choices goal path d → m.PricedBy spend choices goal path u →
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

theorem FrontierBySpec.bestWithin {plans : List (Tradeoff A)}
    (ok : m.FrontierBySpec cost spend choices goal plans) (budget : Nat) :
    match Tradeoff.bestWithin plans budget with
    | none => ∀ path n, ¬m.WithinBy cost spend budget choices goal path n
    | some p => p ∈ plans ∧ m.WithinBy cost spend budget choices goal p.path p.price ∧
        ∀ path n, m.WithinBy cost spend budget choices goal path n → p.price ≤ n := by
  have covers (path : List A) (n : Nat) (hit : m.WithinBy cost spend budget choices goal path n) :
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

private theorem fixed_frontier (plans : List (Tradeoff A)) :
    m.FrontierBySpec cost spend (fun _ => actions) goal plans ↔
      m.FrontierSpec cost spend actions goal plans := by
  simp only [FrontierBySpec,FrontierSpec,CoversRoutesBy,CoversRoutes,pricedBy_fixed]

/-- Exactly the attainable pairs for which no path improves either measure
without worsening the other appear in a complete frontier. -/
theorem FrontierSpec.pair_iff {plans : List (Tradeoff A)}
    (ok : m.FrontierSpec cost spend actions goal plans) (price usage : Nat) :
    (∃ p ∈ plans, p.price = price ∧ p.usage = usage) ↔
      (∃ path, m.Priced cost actions goal path price ∧ m.Priced spend actions goal path usage) ∧
      ∀ path d u, m.Priced cost actions goal path d → m.Priced spend actions goal path u →
        d ≤ price → u ≤ usage → d = price ∧ u = usage := by
  simpa only [pricedBy_fixed] using FrontierBySpec.pair_iff m cost spend (fun _ => actions)
    goal ((m.fixed_frontier cost spend actions goal plans).mpr ok) price usage

theorem FrontierSpec.bestWithin {plans : List (Tradeoff A)}
    (ok : m.FrontierSpec cost spend actions goal plans) (budget : Nat) :
    match Tradeoff.bestWithin plans budget with
    | none => ∀ path n, ¬m.Within cost spend budget actions goal path n
    | some p => p ∈ plans ∧ m.Within cost spend budget actions goal p.path p.price ∧
        ∀ path n, m.Within cost spend budget actions goal path n → p.price ≤ n := by
  simpa only [WithinBy,Within,pricedBy_fixed] using
    FrontierBySpec.bestWithin m cost spend (fun _ => actions) goal
      ((m.fixed_frontier cost spend actions goal plans).mpr ok) budget

variable [DecidableEq S] [Hashable S]

private abbrev Labels (S A : Type) [DecidableEq S] [Hashable S] :=
  Std.HashMap S (List (Tradeoff A))

private def covered (labels : Labels S A) (s : S) (p u : Nat) :=
  (labels.getD s []).any fun x => x.covers p u

-- A label is a lower bound for a path to its state. Only returned plans need replay.
private def checkCoverage (labels : Labels S A) (atState : S → Nat → Nat → Bool)
    (atGoal : Nat → Nat → Bool) :=
  atState m.initial 0 0 &&
  labels.toList.all fun (s,xs) => xs.all fun x =>
    atGoal x.price x.usage ||
      (!goal s && (choices s).all fun a => (m.step s a).all fun c =>
        atState c.state (x.price + cost s a c) (x.usage + spend s a c))

private def closedLabels (labels : Labels S A) (plans : List (Tradeoff A)) :=
  m.checkCoverage cost spend choices goal labels (covered labels)
    (fun p u => plans.any fun x => x.covers p u)

private def indexedCover (idx : BudgetIndex (Tradeoff A)) (p u : Nat) :=
  (idx.lookup u).any fun x => x.price ≤ p

private theorem indexedCover_eq (xs : List (Tradeoff A)) (p u : Nat) :
    indexedCover (Tradeoff.index xs) p u = xs.any (fun x => x.covers p u) :=
  BudgetIndex.lookup_any_le Tradeoff.price Tradeoff.usage xs p u

private def caches (labels : Labels S A) :=
  labels.map fun _ xs => Tradeoff.index xs

private def cachedCover (cache : Std.HashMap S (BudgetIndex (Tradeoff A))) (s : S) (p u : Nat) :=
  cache[s]?.any fun idx => indexedCover idx p u

private theorem cachedCover_eq (labels : Labels S A) (s : S) (p u : Nat) :
    cachedCover (caches labels) s p u = covered labels s p u := by
  rw [cachedCover,caches,Std.HashMap.getElem?_map,covered,Std.HashMap.getD_eq_getD_getElem?]
  cases labels[s]? <;> simp [indexedCover_eq]

private def checkedLabels (labels : Labels S A) (plans : List (Tradeoff A)) :=
  m.checkCoverage cost spend choices goal labels (cachedCover (caches labels))
    (indexedCover (Tradeoff.index plans))

private theorem checkedLabels_eq (labels : Labels S A) (plans : List (Tradeoff A)) :
    m.checkedLabels cost spend choices goal labels plans =
      m.closedLabels cost spend choices goal labels plans := by
  unfold checkedLabels closedLabels
  rw [show cachedCover (caches labels) = covered labels from
    funext fun s => funext fun p => funext fun u => cachedCover_eq labels s p u]
  rw [show indexedCover (Tradeoff.index plans) = fun p u => plans.any (fun x => x.covers p u)
    from funext fun p => funext fun u => indexedCover_eq plans p u]

private theorem label_run {labels : Labels S A} {plans : List (Tradeoff A)}
    (checked : m.closedLabels cost spend choices goal labels plans)
    {s t v : S} {paid used price usage : Nat} (start : covered labels s paid used)
    {path : List A} (allowed : m.Permitted choices s path)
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
      simp [Tradeoff.covers] at hp
      exact ⟨p,mp,by omega,by omega⟩
    obtain ⟨notGoal,edges⟩ := Bool.and_eq_true_iff.mp more
    cases path with
    | nil => simp [pricedFrom] at run; grind
    | cons a rest =>
      have edge := List.all_eq_true.mp edges a allowed.1
      cases hs : m.step s a with
      | none => simp [pricedFrom,hs] at run
      | some c =>
        simp [pricedFrom,hs] at run resource
        simp [hs,covered] at edge
        obtain ⟨y,m,hy⟩ := edge
        simp [Tradeoff.covers] at hy
        exact label_run checked (List.any_eq_true.mpr ⟨y,m,by simp [Tradeoff.covers]; omega⟩)
          (allowed.2 c hs) run resource yes

-- Ordered by increasing usage, surviving prices strictly decrease. A single
-- predecessor suffices to test dominance. Each deleted entry was inserted once.
private abbrev Pending (A : Type) := Std.TreeMap Nat (Tradeoff A)

private def dominatesAt (rows : Pending A) (x : Tradeoff A) :=
  (rows.getEntryLE? x.usage).any fun (_,p) => p.price ≤ x.price

private def insertNew (rows : Pending A) (x : Tradeoff A) : Pending A := Id.run do
  let mut kept := rows
  for _ in [:rows.size] do
    let some (u,y) := kept.getEntryGE? x.usage | break
    if y.price < x.price then break
    kept := kept.erase u
  return kept.insert x.usage x

-- Queue entries share reversed path tails. Discard entries superseded before expansion.
private def exploreLabels (limit : Nat) : Option (Labels S A × List (Tradeoff A)) := Id.run do
  let initial : Tradeoff A := ⟨0,0,[]⟩
  if goal m.initial then return some ((∅ : Labels S A).insert m.initial [initial],[initial])
  let mut labels : Std.HashMap S (Pending A) := ∅
  labels := labels.insert m.initial (insertNew ∅ initial)
  let mut finished : Pending A := ∅
  let mut queue := #[(m.initial,initial)]
  let mut head := 0
  let mut plans : Array (Tradeoff A) := #[]
  for expanded in [:limit+1] do
    -- Skip stale labels without charging an expansion. A finished plan
    -- also covers every extension of a label it dominates.
    let mut next := none
    for i in [head:queue.size] do
      let some (s,x) := queue[i]? | break
      if dominatesAt finished x then continue
      unless ((labels.getD s ∅).get? x.usage).any (fun y => y.price == x.price) do
        continue
      next := some (s,x)
      head := i+1
      break
    let some (s,x) := next | break
    if expanded == limit then return none
    for a in choices s do
      let some c := m.step s a | continue
      let candidate : Tradeoff A :=
        ⟨x.price + cost s a c, x.usage + spend s a c, a :: x.path⟩
      let old := labels.getD c.state ∅
      if dominatesAt old candidate then continue
      labels := labels.insert c.state (insertNew old candidate)
      if goal c.state then
        unless dominatesAt finished candidate do finished := insertNew finished candidate
        plans := plans.push {candidate with path := candidate.path.reverse}
      else
        queue := queue.push (c.state,candidate)
  return some (labels.map (fun _ rows => rows.values),plans.toList)

variable [DecidableEq A]

private def validPlan (p : Tradeoff A) :=
  (m.pricedFromBy cost choices m.initial 0 p.path).any (fun x => goal x.1 && x.2 == p.price) &&
  (m.pricedFrom spend m.initial 0 p.path).any (fun x => goal x.1 && x.2 == p.usage)

omit [DecidableEq S] [Hashable S] in
private theorem validPlan_sound (p : Tradeoff A) (h : m.validPlan cost spend choices goal p) :
    m.PricedBy cost choices goal p.path p.price ∧ m.PricedBy spend choices goal p.path p.usage := by
  simp only [validPlan,Bool.and_eq_true,pricedFromBy_iff,
    Option.any_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨s,n⟩,⟨allowed,run⟩,yes,eq⟩,⟨⟨t,u⟩,spent,hit,same⟩⟩ := h
  exact ⟨⟨allowed,s,by rw [run,← eq],yes⟩,allowed,t,by rw [spent,← same],hit⟩

/-- Return one replay per incomparable pair. The limit counts non-goal
state and cost pairs expanded, including any later superseded. -/
def tradeoffsBy (limit : Nat) : Tradeoffs A :=
  match m.exploreLabels cost spend choices goal limit with
  | none => .cutoff
  | some (labels,candidates) =>
    let plans := Pareto.frontier₂ Tradeoff.price Tradeoff.usage candidates
    if plans.all (m.validPlan cost spend choices goal) &&
        m.checkedLabels cost spend choices goal labels plans then .complete plans
    else .invalidCertificate

theorem tradeoffsBy_sound {limit : Nat} {plans : List (Tradeoff A)}
    (hit : m.tradeoffsBy cost spend choices goal limit = .complete plans) :
    m.FrontierBySpec cost spend choices goal plans := by
  unfold tradeoffsBy at hit
  split at hit
  · contradiction
  · rename_i labels candidates _
    dsimp only at hit
    split at hit
    · rename_i ok
      cases hit
      obtain ⟨valid,closed⟩ := Bool.and_eq_true_iff.mp ok
      rw [checkedLabels_eq] at closed
      refine ⟨fun p h => m.validPlan_sound cost spend choices goal p (List.all_eq_true.mp valid p h),
        ?_,by rw [Pareto.frontier₂_eq]; exact Pareto.pairwise _ _⟩
      rintro path price usage ⟨allowed,t,run,yes⟩ ⟨_,v,res,_⟩
      exact m.label_run cost spend choices goal closed (Bool.and_eq_true_iff.mp closed).1
        allowed run res yes
    · contradiction

/-- Use the same action list at every state. -/
def tradeoffs (limit : Nat) : Tradeoffs A :=
  m.tradeoffsBy cost spend (fun _ => actions) goal limit

theorem tradeoffs_sound {limit : Nat} {plans : List (Tradeoff A)}
    (hit : m.tradeoffs cost spend actions goal limit = .complete plans) :
    m.FrontierSpec cost spend actions goal plans :=
  (m.fixed_frontier cost spend actions goal plans).mp
    (m.tradeoffsBy_sound cost spend (fun _ => actions) goal hit)

end System
end Gamelib
