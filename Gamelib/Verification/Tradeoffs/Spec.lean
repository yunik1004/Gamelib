import Gamelib.Verification.Tradeoffs.Plans
import Gamelib.Core.Pareto
import Gamelib.Verification.CostRoute.Replay

/-! Characterize a complete frontier and its cheapest feasible plans. -/

namespace Gamelib.System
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

theorem frontierBySpec_fixed (plans : List (Tradeoff A)) :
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
    goal ((m.frontierBySpec_fixed cost spend actions goal plans).mpr ok) price usage

theorem FrontierSpec.bestWithin {plans : List (Tradeoff A)}
    (ok : m.FrontierSpec cost spend actions goal plans) (budget : Nat) :
    match Tradeoff.bestWithin plans budget with
    | none => ∀ path n, ¬m.Within cost spend budget actions goal path n
    | some p => p ∈ plans ∧ m.Within cost spend budget actions goal p.path p.price ∧
        ∀ path n, m.Within cost spend budget actions goal path n → p.price ≤ n := by
  simpa only [withinBy_fixed] using
    FrontierBySpec.bestWithin m cost spend (fun _ => actions) goal
      ((m.frontierBySpec_fixed cost spend actions goal plans).mpr ok) budget

end Gamelib.System
