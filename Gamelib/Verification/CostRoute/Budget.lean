import Gamelib.Verification.CostRoute.Certificate

/-! Track a second resource and check prices under an inclusive cap. -/

namespace Gamelib.System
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

theorem within_iff (path : List A) (price : Nat) :
    m.Within cost spend budget actions goal path price ↔
      (m.capped spend budget).Priced (liftCost cost) actions (fun x => goal x.1) path price := by

  simpa only [withinBy_fixed,pricedBy_fixed] using
    m.withinBy_iff cost spend budget (fun _ => actions) goal path price

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Index the distance table by state and cumulative resource use. -/
def checkCostWithinBy (dist : Std.HashMap (S × Nat) Nat) (result : CostRoute A) : Bool :=
  (m.capped spend budget).checkCostBy (liftCost cost) (fun x => choices x.1)
    (fun x => goal x.1) dist result

theorem checkCostWithinBy_sound {dist : Std.HashMap (S × Nat) Nat} {result : CostRoute A}
    (checked : m.checkCostWithinBy cost spend budget choices goal dist result) :
    CostRoute.Spec (m.WithinBy cost spend budget choices goal) result :=
  CostRoute.Spec.transfer ((m.capped spend budget).checkCostBy_sound (liftCost cost)
    (fun x => choices x.1) (fun x => goal x.1) (dist := dist) (result := result) checked)
    (fun path n => (m.withinBy_iff cost spend budget choices goal path n).symm)

/-- Verify a price under a resource cap with the same actions at every state. -/
def checkCostWithin (dist : Std.HashMap (S × Nat) Nat) (result : CostRoute A) : Bool :=
  m.checkCostWithinBy cost spend budget (fun _ => actions) goal dist result

theorem checkCostWithin_sound {dist : Std.HashMap (S × Nat) Nat} {result : CostRoute A}
    (checked : m.checkCostWithin cost spend budget actions goal dist result) :
    CostRoute.Spec (m.Within cost spend budget actions goal) result :=
  CostRoute.Spec.transfer (m.checkCostWithinBy_sound cost spend budget (fun _ => actions)
    goal (dist := dist) (result := result) checked) (m.withinBy_fixed cost spend budget actions goal)

end Gamelib.System
