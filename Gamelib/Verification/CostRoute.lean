import Std.Data.HashMap
import Std.Data.TreeMap
import Gamelib.Verification.Reachability
import Gamelib.Simulation.Dynamics

namespace Gamelib

inductive CostRoute (A : Type) where
  | found (cost : Nat) (path : List A)
  | unreachable
  | cutoff (lowerBound : Nat)
  | invalidCertificate
  deriving DecidableEq, Repr

namespace System
variable {S A E : Type} (m : System S A E) (cost : S → A → Change S E → Nat)

/-- Replay from a given balance of costs already incurred. -/
def pricedFrom (s : S) (paid : Nat) : List A → Option (S × Nat)
  | [] => some (s,paid)
  | a :: rest => do
    let c ← m.step s a
    pricedFrom c.state (paid + cost s a c) rest

theorem pricedFrom_state (s : S) (paid : Nat) (path : List A) :
    (m.pricedFrom cost s paid path).map Prod.fst = (m.runFrom s path).map Change.state := by
  rw [← endpoint_eq]
  induction path generalizing s paid with
  | nil => rfl
  | cons a rest ih =>
    cases h : m.step s a <;> simp [pricedFrom,endpoint,h,ih]

theorem priced_mono {s t : S} {paid amount : Nat} {path : List A}
    (run : m.pricedFrom cost s paid path = some (t,amount)) : paid ≤ amount := by
  induction path generalizing s paid with
  | nil => simp [pricedFrom] at run; omega
  | cons a rest ih =>
    cases h : m.step s a <;> simp [pricedFrom,h] at run
    exact Nat.le_trans (Nat.le_add_right _ _) (ih run)

variable (actions : List A) (goal : S → Bool)

def Priced (path : List A) (amount : Nat) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧
    ∃ s, m.pricedFrom cost m.initial 0 path = some (s,amount) ∧ goal s

theorem reaches_iff_priced (path : List A) :
    m.Reaches actions goal path ↔ ∃ amount, m.Priced cost actions goal path amount := by
  have eq := m.pricedFrom_state cost m.initial 0 path
  unfold Reaches Priced replay
  cases h : m.pricedFrom cost m.initial 0 path <;> cases r : m.runFrom m.initial path <;>
    simp [h,r] at * <;> grind

variable [DecidableEq S] [Hashable S]

/-- Check lower bounds on every path costing strictly less than the bound.
With no bound the checked region must be closed under every supplied action. -/
def excludesCheaper (bound : Option Nat) (dist : Std.HashMap S Nat) :=
  dist[m.initial]? == some 0 &&
  dist.toList.all fun (s,d) =>
    !bound.all (d < ·) || (!goal s && actions.all fun a =>
      (m.step s a).all fun c =>
        let price := d + cost s a c
        !bound.all (price < ·) || dist[c.state]?.any (· ≤ price))

private theorem priced_lower {bound : Option Nat} {dist : Std.HashMap S Nat}
    (checked : m.excludesCheaper cost actions goal bound dist)
    {s t : S} {paid amount d : Nat} (level : dist[s]? = some d) (le : d ≤ paid)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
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
        have e := List.all_eq_true.mp row.2 a (allowed a (by simp))
        simpa [h,within,Option.any_eq_true] using e
      have spent := m.priced_mono cost run
      by_cases no : ∃ b, bound = some b ∧ b ≤ amount
      · exact no
      obtain ⟨n,eq,hne⟩ := edge (below _ _ (by omega) spent no) (below _ _ (by omega) spent no)
      exact ih eq (by omega) (fun x m => allowed x (by simp [m])) run

theorem excludesCheaper_sound {bound : Option Nat} {dist : Std.HashMap S Nat}
    (checked : m.excludesCheaper cost actions goal bound dist)
    {path : List A} {amount : Nat} (hit : m.Priced cost actions goal path amount) :
    ∃ b, bound = some b ∧ b ≤ amount := by
  obtain ⟨allowed,_,run,yes⟩ := hit
  exact m.priced_lower cost actions goal checked (beq_iff_eq.mp (Bool.and_eq_true_iff.mp checked).1)
    (Nat.le_refl 0) allowed run yes

-- Order equal costs by discovery. Ignore superseded queue entries.
private def propose (limit : Nat) : CostRoute A × Std.HashMap S Nat := Id.run do
  let mut dist : Std.HashMap S Nat := (∅ : Std.HashMap S Nat).insert m.initial 0
  let mut queue : Std.TreeMap (Nat × Nat) (S × List A)
      (fun x y => (compare x.1 y.1).then (compare x.2 y.2)) := ∅
  queue := queue.insert (0,0) (m.initial,[])
  let mut serial := 0
  let mut expanded := 0
  -- Each expansion inserts at most one entry per action.
  for _ in [:1 + limit * actions.length] do
    let some (key,(s,path)) := queue.minEntry? | break
    queue := queue.erase key
    let d := key.1
    if dist[s]? != some d then continue
    if goal s then return (.found d path.reverse,dist)
    if expanded == limit then return (.cutoff d,dist)
    expanded := expanded + 1
    for a in actions do
      let some c := m.step s a | continue
      let price := d + cost s a c
      if dist[c.state]?.any (· ≤ price) then continue
      dist := dist.insert c.state price
      serial := serial + 1
      queue := queue.insert (price,serial) (c.state,a::path)
  return (.unreachable,dist)

/-- Optimality covers all finite replays using the supplied actions. -/
def CostSpec : CostRoute A → Prop
  | .found d path => m.Priced cost actions goal path d ∧
      ∀ other n, m.Priced cost actions goal other n → d ≤ n
  | .unreachable => ∀ path, ¬m.Reaches actions goal path
  | .cutoff lower => ∀ path n, m.Priced cost actions goal path n → lower ≤ n
  | .invalidCertificate => True

variable [DecidableEq A]

/-- Check the proposed path and the lower bounds independently of queue ordering. -/
def checkCost (dist : Std.HashMap S Nat) : CostRoute A → Bool
  | .found d path => path.all actions.contains &&
      (m.pricedFrom cost m.initial 0 path).any (fun p => goal p.1 && p.2 == d) &&
      m.excludesCheaper cost actions goal (some d) dist
  | .unreachable => m.excludesCheaper cost actions goal none dist
  | .cutoff d => m.excludesCheaper cost actions goal (some d) dist
  | .invalidCertificate => false

theorem checkCost_sound {dist : Std.HashMap S Nat} {result : CostRoute A}
    (checked : m.checkCost cost actions goal dist result) :
    m.CostSpec cost actions goal result := by
  cases result with
  | invalidCertificate => contradiction
  | found d path =>
    simp only [checkCost,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
      Option.any_eq_true,beq_iff_eq] at checked
    obtain ⟨⟨allowed,⟨⟨s,n⟩,run,yes,rfl⟩⟩,cert⟩ := checked
    refine ⟨⟨allowed,s,run,yes⟩,fun other price hit => ?_⟩
    simpa using m.excludesCheaper_sound cost actions goal cert hit
  | unreachable =>
    intro path hit
    obtain ⟨_,p⟩ := (m.reaches_iff_priced cost actions goal path).mp hit
    obtain ⟨_,eq,_⟩ := m.excludesCheaper_sound cost actions goal (bound := none)
      (dist := dist) checked p
    contradiction
  | cutoff d =>
    intro path price hit
    simpa using m.excludesCheaper_sound cost actions goal (bound := some d) (dist := dist) checked hit

/-- Dijkstra search with a limit on expanded non-goal states. A cutoff supplies
a lower bound, including when the initial state has not yet been expanded. -/
def cheapest (limit : Nat) : CostRoute A :=
  let (result,dist) := m.propose cost actions goal limit
  if m.checkCost cost actions goal dist result then result else .invalidCertificate

theorem cheapest_sound (limit : Nat) :
    m.CostSpec cost actions goal (m.cheapest cost actions goal limit) := by
  unfold cheapest
  dsimp only
  split
  · exact m.checkCost_sound cost actions goal (by assumption)
  · trivial

end System

namespace System
variable {S A E : Type} (m : System S A E)
    (cost spend : S → A → Change S E → Nat) (budget : Nat)

/-- Track cumulative usage. Each accepted step preserves the world's signals. -/
def capped : System (S × Nat) A E where
  initial := (m.initial,0)
  step x a := do
    let c ← m.step x.1 a
    let used := x.2 + spend x.1 a c
    if used ≤ budget then some ⟨(c.state,used),c.signals⟩ else none

/-- Apply the original cost function to a transition with an extra usage counter. -/
def liftCost (x : S × Nat) (a : A) (c : Change (S × Nat) E) :=
  cost x.1 a ⟨c.state.1,c.signals⟩

theorem capped_priced_iff (path : List A) (s t : S) (paid used price usage : Nat)
    (ok : used ≤ budget) :
    (m.capped spend budget).pricedFrom (liftCost cost) (s,used) paid path =
        some ((t,usage),price) ↔
      m.pricedFrom cost s paid path = some (t,price) ∧
      m.pricedFrom spend s used path = some (t,usage) ∧ usage ≤ budget := by
  induction path generalizing s paid used with
  | nil => simp [pricedFrom]; grind
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [pricedFrom,capped,h]
    | some c =>
      by_cases fits : used + spend s a c ≤ budget
      · simpa [pricedFrom,capped,h,fits,liftCost] using
          ih c.state (paid + cost s a c) _ fits
      · simp [pricedFrom,capped,h,fits]
        intro _ run
        have := m.priced_mono spend run
        omega

private theorem run_cons_hit {s t : S} {a : A} {c : Change S E}
    (step : m.step s a = some c) (rest : List A) (signals : List E) :
    m.runFrom s (a::rest) = some ⟨t,signals⟩ ↔
      ∃ tail, m.runFrom c.state rest = some ⟨t,tail⟩ ∧ c.signals ++ tail = signals := by
  cases r : m.runFrom c.state rest <;> simp [runFrom,step,r]
  rename_i v
  cases v
  simp; grind

theorem capped_run_iff (path : List A) (s t : S) (used usage : Nat) (signals : List E)
    (ok : used ≤ budget) :
    (m.capped spend budget).runFrom (s,used) path = some ⟨(t,usage),signals⟩ ↔
      m.runFrom s path = some ⟨t,signals⟩ ∧
      m.pricedFrom spend s used path = some (t,usage) ∧ usage ≤ budget := by
  induction path generalizing s used signals with
  | nil => simp [runFrom,pricedFrom]; grind
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [runFrom,pricedFrom,capped,h]
    | some c =>
      by_cases fits : used + spend s a c ≤ budget
      · have step : (m.capped spend budget).step (s,used) a =
            some ⟨(c.state,used + spend s a c),c.signals⟩ := by simp [capped,h,fits]
        rw [run_cons_hit _ step,run_cons_hit _ h,pricedFrom,h]
        simp only [ih c.state _ _ fits]
        grind
      · simp [runFrom,capped,h,fits,pricedFrom]
        intro _ run
        have := m.priced_mono spend run
        omega

variable (actions : List A) (goal : S → Bool)

/-- A valid replay reaches the goal, pays the stated price and stays within budget. -/
def Within (path : List A) (price : Nat) : Prop :=
  m.Priced cost actions goal path price ∧
    ∃ usage, m.Priced spend actions goal path usage ∧ usage ≤ budget

theorem within_iff (path : List A) (price : Nat) :
    m.Within cost spend budget actions goal path price ↔
      (m.capped spend budget).Priced (liftCost cost) actions (fun x => goal x.1) path price := by
  constructor
  · rintro ⟨⟨allowed,s,run,yes⟩,usage,⟨_,t,used,_⟩,le⟩
    have same := (m.pricedFrom_state cost m.initial 0 path).trans
      (m.pricedFrom_state spend m.initial 0 path).symm
    simp [run,used] at same
    subst t
    exact ⟨allowed,(s,usage),(m.capped_priced_iff cost spend budget path m.initial s 0 0 price usage
      (Nat.zero_le _)).mpr ⟨run,used,le⟩,yes⟩
  · rintro ⟨allowed,⟨s,usage⟩,run,yes⟩
    obtain ⟨paid,used,le⟩ := (m.capped_priced_iff cost spend budget path m.initial s 0 0 price usage
      (Nat.zero_le _)).mp run
    exact ⟨⟨allowed,s,paid,yes⟩,usage,⟨allowed,s,used,yes⟩,le⟩

/-- Charging one unit per accepted input counts every step, including pauses. -/
theorem priced_one_iff (path : List A) (n : Nat) :
    m.Priced (fun _ _ _ => 1) actions goal path n ↔
      m.Reaches actions goal path ∧ n = path.length := by
  have count (s t : S) (paid amount : Nat) (xs : List A)
      (run : m.pricedFrom (fun _ _ _ => 1) s paid xs = some (t,amount)) :
      amount = paid + xs.length := by
    induction xs generalizing s paid with
    | nil => simp [pricedFrom] at run ⊢; omega
    | cons a rest ih =>
      cases h : m.step s a <;> simp [pricedFrom,h] at run
      have := ih _ _ run
      simp; omega
  rw [m.reaches_iff_priced (fun _ _ _ => 1)]
  have unique (k : Nat) (h : m.Priced (fun _ _ _ => 1) actions goal path k) :
      k = path.length := by
    obtain ⟨_,t,run,_⟩ := h
    simpa using count _ t _ _ _ run
  constructor
  · exact fun hit => ⟨⟨n,hit⟩,unique n hit⟩
  · rintro ⟨⟨k,hit⟩,rfl⟩
    rwa [← unique k hit]

theorem within_steps_iff (path : List A) (price : Nat) :
    m.Within cost (fun _ _ _ => 1) budget actions goal path price ↔
      m.Priced cost actions goal path price ∧ path.length ≤ budget := by
  simp only [Within,priced_one_iff]
  constructor
  · rintro ⟨hit,_,⟨_,rfl⟩,le⟩
    exact ⟨hit,le⟩
  · rintro ⟨hit,le⟩
    exact ⟨hit,_,⟨(m.reaches_iff_priced cost ..).mpr ⟨_,hit⟩,rfl⟩,le⟩

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Minimize one cost while imposing an inclusive upper bound on another. -/
def cheapestWithin (limit : Nat) :=
  (m.capped spend budget).cheapest (liftCost cost) actions (fun x => goal x.1) limit

theorem cheapestWithin_sound (limit : Nat) :
    match m.cheapestWithin cost spend budget actions goal limit with
    | .found d path => m.Within cost spend budget actions goal path d ∧
        ∀ other n, m.Within cost spend budget actions goal other n → d ≤ n
    | .unreachable => ∀ path n, ¬m.Within cost spend budget actions goal path n
    | .cutoff lower => ∀ path n, m.Within cost spend budget actions goal path n → lower ≤ n
    | .invalidCertificate => True := by
  have h := (m.capped spend budget).cheapest_sound (liftCost cost) actions (fun x => goal x.1) limit
  unfold cheapestWithin
  cases res : (m.capped spend budget).cheapest (liftCost cost) actions (fun x => goal x.1) limit <;>
    rw [res] at h
  · exact ⟨(m.within_iff ..).mpr h.1,fun other n hit => h.2 other n ((m.within_iff ..).mp hit)⟩
  · intro path n hit
    exact h path (((m.capped spend budget).reaches_iff_priced (liftCost cost) actions
      (fun x => goal x.1) path).mpr ⟨n,(m.within_iff ..).mp hit⟩)
  · exact fun path n hit => h path n ((m.within_iff ..).mp hit)
  · trivial

end System
end Gamelib
