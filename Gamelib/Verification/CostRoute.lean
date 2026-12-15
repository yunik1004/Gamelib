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

/-- Compare against every finite path that satisfies the price predicate. -/
def CostRoute.Spec {A : Type} (valid : List A → Nat → Prop) : CostRoute A → Prop
  | .found d path => valid path d ∧ ∀ other n, valid other n → d ≤ n
  | .unreachable => ∀ path n, ¬valid path n
  | .cutoff lower => ∀ path n, valid path n → lower ≤ n
  | .invalidCertificate => True

theorem CostRoute.Spec.transfer {A : Type} {p q : List A → Nat → Prop} {result : CostRoute A}
    (h : CostRoute.Spec p result) (eq : ∀ path n, p path n ↔ q path n) :
    CostRoute.Spec q result := by
  rwa [← show p = q from funext fun path => funext fun n => propext (eq path n)]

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

variable (actions : List A) (choices : S → List A) (goal : S → Bool)

def Priced (path : List A) (amount : Nat) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧
    ∃ s, m.pricedFrom cost m.initial 0 path = some (s,amount) ∧ goal s

theorem reaches_iff_priced (path : List A) :
    m.Reaches actions goal path ↔ ∃ amount, m.Priced cost actions goal path amount := by
  have eq := m.pricedFrom_state cost m.initial 0 path
  unfold Reaches Priced replay
  cases h : m.pricedFrom cost m.initial 0 path <;> cases r : m.runFrom m.initial path <;>
    simp [h,r] at * <;> grind

def PricedBy (path : List A) (amount : Nat) : Prop :=
  m.Permitted choices m.initial path ∧
    ∃ s, m.pricedFrom cost m.initial 0 path = some (s,amount) ∧ goal s

theorem pricedBy_fixed (path : List A) (amount : Nat) :
    m.PricedBy cost (fun _ => actions) goal path amount ↔
      m.Priced cost actions goal path amount := by
  apply and_congr_left
  rintro ⟨t,run,_⟩
  constructor
  · intro allowed
    generalize m.initial = s at allowed run
    generalize 0 = paid at run
    induction path generalizing s paid with
    | nil => simp
    | cons a rest ih =>
      refine List.forall_mem_cons.mpr ⟨allowed.1,?_⟩
      cases step : m.step s a with
      | none => simp [pricedFrom,step] at run
      | some c =>
        simp [pricedFrom,step] at run
        exact ih _ (allowed.2 c step) _ run
  · exact m.permitted_fixed actions

theorem reachesBy_iff_pricedBy (path : List A) :
    m.ReachesBy choices goal path ↔ ∃ amount, m.PricedBy cost choices goal path amount := by
  have eq := m.pricedFrom_state cost m.initial 0 path
  unfold ReachesBy PricedBy replay
  cases h : m.pricedFrom cost m.initial 0 path <;> cases r : m.runFrom m.initial path <;>
    simp [h,r] at * <;> grind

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
    (path := path) ⟨m.permitted_fixed actions hit.1,hit.2⟩

-- Order equal costs by discovery. Keep one queue entry per pending state.
private def propose (limit : Nat) : CostRoute A × Std.HashMap S Nat := Id.run do
  let mut dist : Std.HashMap S Nat := (∅ : Std.HashMap S Nat).insert m.initial 0
  let mut queue : Std.TreeMap (Nat × Nat) (S × List A)
      (fun x y => (compare x.1 y.1).then (compare x.2 y.2)) := ∅
  queue := queue.insert (0,0) (m.initial,[])
  let mut serial := 0
  let mut pending : Std.HashMap S (Nat × Nat) := ∅
  for expanded in [:limit+1] do
    let some (key,(s,path)) := queue.minEntry? | break
    queue := queue.erase key
    let d := key.1
    pending := pending.erase s
    if goal s then return (.found d path.reverse,dist)
    if expanded == limit then return (.cutoff d,dist)
    for a in choices s do
      let some c := m.step s a | continue
      let price := d + cost s a c
      if dist[c.state]?.any (· ≤ price) then continue
      dist := dist.insert c.state price
      serial := serial + 1
      if let some old := pending[c.state]? then queue := queue.erase old
      pending := pending.insert c.state (price,serial)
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

/-- Replay a price trace, checking the input list at each visited state. -/
def pricedFromBy (s : S) (paid : Nat) : List A → Option (S × Nat)
  | [] => some (s,paid)
  | a :: rest => do
    guard (a ∈ choices s)
    let c ← m.step s a
    pricedFromBy c.state (paid + cost s a c) rest

omit [DecidableEq S] [Hashable S] in
theorem pricedFromBy_iff (s : S) (paid : Nat) (path : List A) (result : S × Nat) :
    m.pricedFromBy cost choices s paid path = some result ↔
      m.Permitted choices s path ∧ m.pricedFrom cost s paid path = some result := by
  induction path generalizing s paid with
  | nil => simp [pricedFromBy,Permitted,pricedFrom]
  | cons a rest ih =>
    by_cases mem : a ∈ choices s
    · cases h : m.step s a <;>
        simp [pricedFromBy,Permitted,pricedFrom,guard,mem,h,ih]
    · simp [pricedFromBy,Permitted,guard,mem,failure]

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

/-- Dijkstra search over state-dependent choices. The limit counts non-goal expansions. -/
def cheapestBy (limit : Nat) : CostRoute A :=
  let (result,dist) := m.propose cost choices goal limit
  if m.checkCostBy cost choices goal dist result then result else .invalidCertificate

theorem cheapestBy_sound (limit : Nat) :
    CostRoute.Spec (m.PricedBy cost choices goal) (m.cheapestBy cost choices goal limit) := by
  unfold cheapestBy
  dsimp only
  split
  · exact m.checkCostBy_sound cost choices goal (by assumption)
  · trivial

/-- Check the proposed path and the lower bounds independently of queue ordering. -/
def checkCost (dist : Std.HashMap S Nat) : CostRoute A → Bool :=
  m.checkCostBy cost (fun _ => actions) goal dist

theorem checkCost_sound {dist : Std.HashMap S Nat} {result : CostRoute A}
    (checked : m.checkCost cost actions goal dist result) :
    m.CostSpec cost actions goal result := by
  have ok := m.checkCostBy_sound cost (fun _ => actions) goal (dist := dist)
    (result := result) checked
  cases result <;> simp only [CostRoute.Spec,CostSpec,pricedBy_fixed,reaches_iff_priced
    (cost := cost)] at ok ⊢ <;> grind

/-- Dijkstra search with a limit on expanded non-goal states. A cutoff supplies
a lower bound, including when the initial state has not yet been expanded. -/
def cheapest (limit : Nat) : CostRoute A :=
  m.cheapestBy cost (fun _ => actions) goal limit

theorem cheapest_sound (limit : Nat) :
    m.CostSpec cost actions goal (m.cheapest cost actions goal limit) := by
  unfold cheapest cheapestBy
  dsimp only
  split
  · exact m.checkCost_sound cost actions goal (dist := _) (by assumption)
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

variable (actions : List A) (choices : S → List A) (goal : S → Bool)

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

/-- Meet the resource cap and select each action from its source state's menu. -/
def WithinBy (path : List A) (price : Nat) : Prop :=
  m.PricedBy cost choices goal path price ∧
    ∃ usage, m.PricedBy spend choices goal path usage ∧ usage ≤ budget

private theorem capped_permitted {s : S} {used paid : Nat} {path : List A}
    {out : (S × Nat) × Nat}
    (run : (m.capped spend budget).pricedFrom (liftCost cost) (s,used) paid path = some out) :
    (m.capped spend budget).Permitted (fun x => choices x.1) (s,used) path ↔
      m.Permitted choices s path := by
  induction path generalizing s used paid with
  | nil => simp [Permitted]
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [pricedFrom,capped,step] at run
    | some c =>
      by_cases fits : used + spend s a c ≤ budget
      · have next : (m.capped spend budget).step (s,used) a =
            some ⟨(c.state,used + spend s a c),c.signals⟩ := by simp [capped,step,fits]
        simp only [pricedFrom,next] at run
        simp [Permitted,next,step,ih run]
      · simp [pricedFrom,capped,step,fits] at run

theorem withinBy_iff (path : List A) (price : Nat) :
    m.WithinBy cost spend budget choices goal path price ↔
      (m.capped spend budget).PricedBy (liftCost cost) (fun x => choices x.1)
        (fun x => goal x.1) path price := by
  constructor
  · rintro ⟨⟨allowed,s,run,yes⟩,usage,⟨_,t,used,_⟩,le⟩
    have same := (m.pricedFrom_state cost m.initial 0 path).trans
      (m.pricedFrom_state spend m.initial 0 path).symm
    simp [run,used] at same
    subst t
    have cappedRun := (m.capped_priced_iff cost spend budget path m.initial s 0 0 price usage
      (Nat.zero_le _)).mpr ⟨run,used,le⟩
    exact ⟨(m.capped_permitted cost spend budget choices cappedRun).mpr allowed,(s,usage),cappedRun,yes⟩
  · rintro ⟨allowed,⟨s,usage⟩,run,yes⟩
    have ok := (m.capped_permitted cost spend budget choices
      (s := m.initial) (used := 0) run).mp allowed
    obtain ⟨paid,used,le⟩ := (m.capped_priced_iff cost spend budget path m.initial s 0 0 price usage
      (Nat.zero_le _)).mp run
    exact ⟨⟨ok,s,paid,yes⟩,usage,⟨ok,s,used,yes⟩,le⟩

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Minimize cost with state-dependent choices and an inclusive resource cap. -/
def cheapestWithinBy (limit : Nat) :=
  (m.capped spend budget).cheapestBy (liftCost cost) (fun x => choices x.1) (fun x => goal x.1) limit

theorem cheapestWithinBy_sound (limit : Nat) :
    CostRoute.Spec (m.WithinBy cost spend budget choices goal)
      (m.cheapestWithinBy cost spend budget choices goal limit) :=
  CostRoute.Spec.transfer ((m.capped spend budget).cheapestBy_sound (liftCost cost)
    (fun x => choices x.1) (fun x => goal x.1) limit)
    (fun path n => (m.withinBy_iff cost spend budget choices goal path n).symm)

/-- Minimize one cost while imposing an inclusive upper bound on another. -/
def cheapestWithin (limit : Nat) :=
  m.cheapestWithinBy cost spend budget (fun _ => actions) goal limit

theorem cheapestWithin_sound (limit : Nat) :
    match m.cheapestWithin cost spend budget actions goal limit with
    | .found d path => m.Within cost spend budget actions goal path d ∧
        ∀ other n, m.Within cost spend budget actions goal other n → d ≤ n
    | .unreachable => ∀ path n, ¬m.Within cost spend budget actions goal path n
    | .cutoff lower => ∀ path n, m.Within cost spend budget actions goal path n → lower ≤ n
    | .invalidCertificate => True := by
  have ok : CostRoute.Spec (m.Within cost spend budget actions goal)
      (m.cheapestWithin cost spend budget actions goal limit) :=
    CostRoute.Spec.transfer (m.cheapestWithinBy_sound cost spend budget (fun _ => actions) goal limit)
      (by intros; simp only [WithinBy,Within,pricedBy_fixed])
  cases h : m.cheapestWithin cost spend budget actions goal limit <;> rw [h] at ok <;> exact ok

end System
end Gamelib
