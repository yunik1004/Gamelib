import Gamelib.Verification.Reachability.Path

/-! Price supplied paths and express inclusive resource limits. -/

namespace Gamelib.System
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

variable (spend : S → A → Change S E → Nat) (budget : Nat)
variable (actions : List A) (choices : S → List A) (goal : S → Bool)

def Priced (path : List A) (amount : Nat) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧
    ∃ s, m.pricedFrom cost m.initial 0 path = some (s,amount) ∧ goal s

def PricedBy (path : List A) (amount : Nat) : Prop :=
  m.Permitted choices m.initial path ∧
    ∃ s, m.pricedFrom cost m.initial 0 path = some (s,amount) ∧ goal s

theorem pricedBy_fixed (path : List A) (amount : Nat) :
    m.PricedBy cost (fun _ => actions) goal path amount ↔
      m.Priced cost actions goal path amount := by
  apply and_congr_left
  rintro ⟨t,run,_⟩
  apply m.permitted_fixed_iff actions (t := t)
  rw [endpoint_eq,← pricedFrom_state m cost m.initial 0 path,run]
  rfl

theorem reachesBy_iff_pricedBy (path : List A) :
    m.ReachesBy choices goal path ↔ ∃ amount, m.PricedBy cost choices goal path amount := by
  have eq := m.pricedFrom_state cost m.initial 0 path
  unfold ReachesBy PricedBy replay
  cases h : m.pricedFrom cost m.initial 0 path <;> cases r : m.runFrom m.initial path <;>
    simp [h,r] at * <;> grind

theorem reaches_iff_priced (path : List A) :
    m.Reaches actions goal path ↔ ∃ amount, m.Priced cost actions goal path amount := by
  simpa only [reachesBy_fixed,pricedBy_fixed] using
    m.reachesBy_iff_pricedBy cost (fun _ => actions) goal path

/-- Continue a priced replay with the accumulated balance and endpoint. -/
theorem pricedFrom_append (s : S) (paid : Nat) (xs ys : List A) :
    m.pricedFrom cost s paid (xs ++ ys) =
      (m.pricedFrom cost s paid xs).bind fun p => m.pricedFrom cost p.1 p.2 ys := by
  induction xs generalizing s paid with
  | nil => rfl
  | cons a xs ih => cases h : m.step s a <;> simp [pricedFrom,h,ih]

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


/-- A valid replay reaches the goal, pays the stated price and stays within budget. -/
def Within (path : List A) (price : Nat) : Prop :=
  m.Priced cost actions goal path price ∧
    ∃ usage, m.Priced spend actions goal path usage ∧ usage ≤ budget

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

theorem withinBy_fixed (path : List A) (price : Nat) :
    m.WithinBy cost spend budget (fun _ => actions) goal path price ↔
      m.Within cost spend budget actions goal path price := by
  simp only [WithinBy,Within,pricedBy_fixed]

variable [DecidableEq A]

/-- Replay a price trace, checking the input list at each visited state. -/
def pricedFromBy (s : S) (paid : Nat) : List A → Option (S × Nat)
  | [] => some (s,paid)
  | a :: rest => do
    guard (a ∈ choices s)
    let c ← m.step s a
    pricedFromBy c.state (paid + cost s a c) rest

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

/-- The same choices govern a complete recording and its consecutive chunks. -/
theorem pricedFromBy_append (s : S) (paid : Nat) (xs ys : List A) :
    m.pricedFromBy cost choices s paid (xs ++ ys) =
      (m.pricedFromBy cost choices s paid xs).bind fun p =>
        m.pricedFromBy cost choices p.1 p.2 ys := by
  induction xs generalizing s paid with
  | nil => rfl
  | cons a xs ih =>
    by_cases mem : a ∈ choices s
    · cases h : m.step s a <;> simp [pricedFromBy,guard,mem,h,ih]
    · simp [pricedFromBy,guard,mem,failure]

theorem pricedFromBy_state (s : S) (paid : Nat) (path : List A) :
    (m.pricedFromBy cost choices s paid path).map Prod.fst = m.endpointBy choices s path := by
  induction path generalizing s paid with
  | nil => rfl
  | cons a xs ih =>
    by_cases mem : a ∈ choices s
    · cases h : m.step s a <;> simp [pricedFromBy,endpointBy,guard,mem,h,ih]
    · simp [pricedFromBy,endpointBy,guard,mem,failure]

end Gamelib.System
