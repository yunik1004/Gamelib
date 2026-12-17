import Gamelib.Logic.Bands.Basic

namespace Gamelib.Cadence

/-- Event zero fires at the initial delay. Event i fires i periods later. -/
structure Bound (Id : Type) where
  id : Id
  index : Nat
  tick : Nat
  deriving Repr, DecidableEq

/-- Each event must fire strictly after its lower bounds and at or before
its upper bounds. All events share a positive delay and period. -/
structure Schedule (Id : Type) where
  after : List (Bound Id) := []
  byTick : List (Bound Id) := []
  deriving Repr, DecidableEq

variable {Id : Type}

namespace Schedule
variable (s : Schedule Id)

def Fits (delay period : Nat) :=
  0 < delay ∧ 0 < period ∧
    (∀ a ∈ s.after, a.tick < delay + a.index * period) ∧
    (∀ b ∈ s.byTick, delay + b.index * period ≤ b.tick)

private def lower : List (Bound (Option Id)) :=
  ⟨none,0,0⟩ :: s.after.map fun a => ⟨some a.id,a.index,a.tick⟩

private def first (p : Nat) (a : Bound (Option Id)) := a.tick - a.index * p + 1

private def earliest (p : Nat) :=
  first p (s.lower.maxOn (first p) (by simp [lower]))

private theorem earliest_iff (p d : Nat) :
    s.earliest p ≤ d ↔ 0 < d ∧ ∀ a ∈ s.after, a.tick < d + a.index * p := by
  have eq : s.earliest p ≤ d ↔ ∀ a ∈ s.lower, first p a ≤ d :=
    ⟨fun h _ m => Nat.le_trans (List.le_apply_maxOn_of_mem m) h,
     fun h => h _ List.maxOn_mem⟩
  rw [eq]
  simp [lower,first]
  constructor
  · rintro ⟨h,f⟩
    exact ⟨h,fun a m => by have := f a m; omega⟩
  · rintro ⟨h,f⟩
    exact ⟨h,fun a m => by have := f a m; omega⟩

/-- Each row pairs a lower bound with an upper bound. A missing lower
ID represents the requirement that the initial delay be positive. -/
private def pair (a : Bound (Option Id)) (b : Bound Id) : Band (Option Id × Id) :=
  let ids := (a.id,b.id)
  if b.index < a.index then
    ⟨"", (a.tick - b.tick) / (a.index - b.index) + 1, none, ids⟩
  else if b.tick ≤ a.tick then ⟨"",1,some 1,ids⟩
  else if a.index = b.index then ⟨"",1,none,ids⟩
  else ⟨"",1,some ((b.tick - a.tick - 1) / (b.index - a.index) + 1),ids⟩

private theorem pair_iff (a : Bound (Option Id)) (b : Bound Id) {p : Nat} (pos : 0 < p) :
    (pair a b).accepts p ↔ a.tick + b.index * p < b.tick + a.index * p := by
  unfold pair
  split
  next h =>
    have diff := Nat.sub_pos_of_lt h
    simp only [Band.accepts,Option.any_none,Bool.not_false,Bool.and_true,decide_eq_true_eq,
      Nat.succ_le_iff,Nat.div_lt_iff_lt_mul diff]
    rw [Nat.mul_comm p,Nat.sub_mul]
    have := Nat.mul_lt_mul_of_pos_right h pos
    omega
  next h =>
    have le := Nat.mul_le_mul_right p (Nat.le_of_not_gt h)
    split
    · simp [Band.accepts]; omega
    · split
      next eq => simp [Band.accepts,eq]; omega
      next ne =>
        have diff : 0 < b.index - a.index := by omega
        simp only [Band.accepts,Bool.and_eq_true,Option.any_some,Bool.not_eq_true',
          decide_eq_true_eq,decide_eq_false_iff_not,Nat.succ_le_iff,Nat.not_lt,
          Nat.le_div_iff_mul_le diff]
        rw [Nat.mul_comm p,Nat.sub_mul]
        omega

def periodLimits := s.lower.flatMap fun a => s.byTick.map (pair a)

private def positive : Band Unit := ⟨"",1,none,()⟩

/-- All periods that admit a positive delay, without a search horizon. -/
def periods := s.periodLimits.foldl Band.intersect positive

/-- Initial delays for one chosen period. -/
def delays (p : Nat) : Band Unit :=
  let base : Band Unit := ⟨"",s.earliest p,if p = 0 then some 0 else none,()⟩
  let limits := s.byTick.map fun b =>
    (⟨"",1,some (b.tick - b.index * p + 1),b.id⟩ : Band Id)
  limits.foldl Band.intersect base

theorem delays_iff (d p : Nat) : (s.delays p).accepts d ↔ s.Fits d p := by
  unfold delays
  dsimp only
  rw [Band.fold_accepts]
  by_cases h : p = 0
  · simp [Band.accepts,h,Fits]
  simp [Band.accepts,h,earliest_iff,Fits]
  constructor
  · rintro ⟨⟨pos,lower⟩,upper⟩
    exact ⟨pos,by omega,lower,fun b m => by have := upper b m; omega⟩
  · rintro ⟨pos,_,lower,upper⟩
    exact ⟨⟨pos,lower⟩,fun b m => by have := upper b m; omega⟩

theorem periods_iff (p : Nat) : s.periods.accepts p ↔ ∃ d, s.Fits d p := by
  rw [periods,Band.fold_accepts]
  have base : positive.accepts p ↔ 0 < p := by simp [positive,Band.accepts]; exact decide_eq_true_iff
  rw [base]
  simp only [periodLimits,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · rintro ⟨pos,all⟩
    obtain ⟨start,lo⟩ := (s.earliest_iff p _).mp (Nat.le_refl _)
    refine ⟨s.earliest p,start,pos,lo,?_⟩
    intro b hb
    let a := s.lower.maxOn (first p) (by simp [Schedule.lower])
    have h := (pair_iff a b pos).mp (all a List.maxOn_mem b hb)
    have bound := (pair_iff ⟨none,0,0⟩ b pos).mp (all ⟨none,0,0⟩ (by simp [Schedule.lower]) b hb)
    simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero] at bound
    change first p a + b.index * p ≤ b.tick
    unfold first
    omega
  · rintro ⟨d,start,pos,lower,upper⟩
    refine ⟨pos,?_⟩
    intro a ha b hb
    apply (pair_iff a b pos).mpr
    have firstLe := Nat.le_trans (List.le_apply_maxOn_of_mem (f := first p) ha)
      ((s.earliest_iff p d).mpr ⟨start,lower⟩)
    unfold first at firstLe
    have := upper b hb
    omega

/-- Preserve the period whenever possible, then minimize the delay change. -/
def fit (delay period : Nat) : Option (Nat × Nat) := do
  let p ← s.periods.closest? period
  let d ← (s.delays p).closest? delay
  return (d,p)

theorem fit_spec (delay period : Nat) :
    match s.fit delay period with
    | none => ∀ d p, ¬ s.Fits d p
    | some (d,p) => s.Fits d p ∧ ∀ x y, s.Fits x y →
        (y ≠ p → (p-period)+(period-p) < (y-period)+(period-y)) ∧
        (y = p → x ≠ d → (d-delay)+(delay-d) < (x-delay)+(delay-x)) := by
  have ps := s.periods.closest?_spec period
  unfold fit
  cases hp : s.periods.closest? period <;> rw [hp] at ps
  · exact fun d p ok => ps p ((s.periods_iff p).mpr ⟨d,ok⟩)
  next p =>
    have ds := (s.delays p).closest?_spec delay
    dsimp only [Bind.bind,Option.bind]
    cases hd : (s.delays p).closest? delay <;> rw [hd] at ds
    · obtain ⟨d,ok⟩ := (s.periods_iff p).mp ps.1
      exact (ds d ((s.delays_iff d p).mpr ok)).elim
    next d =>
      refine ⟨(s.delays_iff d p).mp ds.1,?_⟩
      intro x y ok
      exact ⟨ps.2 y ((s.periods_iff y).mpr ⟨x,ok⟩),
        fun eq => ds.2 x ((s.delays_iff x p).mpr (eq ▸ ok))⟩

end Schedule
end Gamelib.Cadence
