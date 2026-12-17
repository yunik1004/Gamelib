import Gamelib.Verification.CostRoute.Replay
import Gamelib.Verification.CostRoute.Result
import Std.Data.HashMap

/-! Verify route costs and lower bounds without a priority queue. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E) (cost : S → A → Change S E → Nat)

variable (actions : List A) (choices : S → List A) (goal : S → Bool)

/-- Optimality covers all finite replays using the supplied actions. -/
def CostSpec : CostRoute A → Prop
  | .found d path => m.Priced cost actions goal path d ∧
      ∀ other n, m.Priced cost actions goal other n → d ≤ n
  | .unreachable => ∀ path, ¬m.Reaches actions goal path
  | .cutoff lower => ∀ path n, m.Priced cost actions goal path n → lower ≤ n
  | .invalidCertificate => True

theorem costSpec_iff (result : CostRoute A) :
    m.CostSpec cost actions goal result ↔ CostRoute.Spec (m.Priced cost actions goal) result := by
  cases result <;> simp [CostSpec,CostRoute.Spec,reaches_iff_priced (cost := cost)]

variable [DecidableEq S] [Hashable S]

/-- Check lower bounds on every path costing strictly less than the bound.
With no bound the checked region must be closed under every supplied action. -/
def excludesCheaperBy (bound : Option Nat) (dist : Std.HashMap S Nat) :=
  dist[m.initial]? == some 0 &&
  dist.toList.all fun (s,d) =>
    !bound.all (d < ·) || (!goal s && (choices s).all fun a =>
      (m.step s a).all fun c =>
        let price := d + cost s a c
        !bound.all (price < ·) || dist[c.state]?.any (· ≤ price))

private theorem priced_lower {bound : Option Nat} {dist : Std.HashMap S Nat}
    (checked : m.excludesCheaperBy cost choices goal bound dist)
    {s t : S} {paid amount d : Nat} (level : dist[s]? = some d) (le : d ≤ paid)
    {path : List A} (allowed : m.Permitted choices s path)
    (run : m.pricedFrom cost s paid path = some (t,amount)) (yes : goal t) :
    ∃ b, bound = some b ∧ b ≤ amount := by
  have below (p q : Nat) (h : p ≤ q) (finish : q ≤ amount) (no : ¬ ∃ b, bound = some b ∧ b ≤ amount) :
      bound.all (p < ·) := by
    cases bound <;> simp_all [Option.all] <;> omega
  induction path generalizing s paid d with
  | nil =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    simp [pricedFrom] at run
    obtain ⟨rfl,rfl⟩ := run
    cases bound <;> simp_all [Option.all] <;> omega
  | cons a rest ih =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    cases h : m.step s a with
    | none => simp [pricedFrom,h] at run
    | some c =>
      simp [pricedFrom,h] at run
      have edge : bound.all (d < ·) → bound.all (d + cost s a c < ·) →
          ∃ n, dist[c.state]? = some n ∧ n ≤ d + cost s a c := by
        intro here within
        simp only [here,Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
        have e := List.all_eq_true.mp row.2 a allowed.1
        simpa [h,within,Option.any_eq_true] using e
      have spent := m.priced_mono cost run
      by_cases no : ∃ b, bound = some b ∧ b ≤ amount
      · exact no
      obtain ⟨n,eq,hne⟩ := edge (below _ _ (by omega) spent no) (below _ _ (by omega) spent no)
      exact ih eq (by omega) (allowed.2 c h) run

theorem excludesCheaperBy_sound {bound : Option Nat} {dist : Std.HashMap S Nat}
    (checked : m.excludesCheaperBy cost choices goal bound dist)
    {path : List A} {amount : Nat} (hit : m.PricedBy cost choices goal path amount) :
    ∃ b, bound = some b ∧ b ≤ amount := by
  obtain ⟨allowed,_,run,yes⟩ := hit
  exact m.priced_lower cost choices goal checked (beq_iff_eq.mp (Bool.and_eq_true_iff.mp checked).1)
    (Nat.le_refl 0) allowed run yes

def excludesCheaper (bound : Option Nat) (dist : Std.HashMap S Nat) :=
  m.excludesCheaperBy cost (fun _ => actions) goal bound dist

theorem excludesCheaper_sound {bound : Option Nat} {dist : Std.HashMap S Nat}
    (checked : m.excludesCheaper cost actions goal bound dist)
    {path : List A} {amount : Nat} (hit : m.Priced cost actions goal path amount) :
    ∃ b, bound = some b ∧ b ≤ amount :=
  m.excludesCheaperBy_sound cost (fun _ => actions) goal checked
    (path := path) ((m.pricedBy_fixed cost actions goal path amount).mpr hit)

variable [DecidableEq A]

/-- Check a price certificate using only actions available at each source state. -/
def checkCostBy (dist : Std.HashMap S Nat) : CostRoute A → Bool
  | .found d path =>
      (m.pricedFromBy cost choices m.initial 0 path).any (fun p => goal p.1 && p.2 == d) &&
      m.excludesCheaperBy cost choices goal (some d) dist
  | .unreachable => m.excludesCheaperBy cost choices goal none dist
  | .cutoff d => m.excludesCheaperBy cost choices goal (some d) dist
  | .invalidCertificate => false

theorem checkCostBy_sound {dist : Std.HashMap S Nat} {result : CostRoute A}
    (checked : m.checkCostBy cost choices goal dist result) :
    CostRoute.Spec (m.PricedBy cost choices goal) result := by
  cases result with
  | invalidCertificate => contradiction
  | found d path =>
    simp only [checkCostBy,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq,pricedFromBy_iff] at checked
    obtain ⟨⟨⟨s,n⟩,⟨allowed,run⟩,yes,rfl⟩,cert⟩ := checked
    refine ⟨⟨allowed,s,run,yes⟩,fun other price hit => ?_⟩
    simpa using m.excludesCheaperBy_sound cost choices goal cert hit
  | unreachable =>
    intro path n hit
    obtain ⟨_,eq,_⟩ := m.excludesCheaperBy_sound cost choices goal (bound := none)
      (dist := dist) checked hit
    contradiction
  | cutoff d =>
    intro path price hit
    simpa using m.excludesCheaperBy_sound cost choices goal (bound := some d) (dist := dist) checked hit

/-- Check the proposed path and the lower bounds independently of queue ordering. -/
def checkCost (dist : Std.HashMap S Nat) : CostRoute A → Bool :=
  m.checkCostBy cost (fun _ => actions) goal dist

theorem checkCost_sound {dist : Std.HashMap S Nat} {result : CostRoute A}
    (checked : m.checkCost cost actions goal dist result) :
    m.CostSpec cost actions goal result := by
  have ok := m.checkCostBy_sound cost (fun _ => actions) goal (dist := dist)
    (result := result) checked

  exact (m.costSpec_iff cost actions goal result).mpr
    (ok.transfer (m.pricedBy_fixed cost actions goal))

end Gamelib.System
