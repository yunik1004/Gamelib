import Gamelib.Time.TimedModifier.Value
import Gamelib.Time.Capacity.Integral
import Gamelib.Time.RateTarget
import Gamelib.Time.Capacity.Peak.Score

/-! Evaluate stat changes over the effective lifetimes of bookings. -/

namespace Gamelib.TimedEffect

variable {K : Type} (plan : Plan K (List Modifier)) (base : Rat) (ok : Rat → Bool)

/-- Sum the stat as a per-tick rate over [start,start+duration). -/
def total (start duration : Nat) :=
  Capacity.integralRatOn () plan start duration (evaluate base)

theorem total_eq (start duration : Nat) :
    total plan base start duration =
      ((List.range' start duration).map (value plan base)).sum :=
  Capacity.integralRatOn_eq () plan start duration (evaluate base)

theorem total_split (start a b : Nat) :
    total plan base start (a+b) =
      total plan base start a + total plan base (start+a) b :=
  Capacity.integralRatOn_split () plan (evaluate base) start a b

/-- Return elapsed ticks to accumulate at least the goal from zero at start. -/
def timeTo? (start : Nat) (goal : Rat) :=
  Capacity.firstTotal? () plan (evaluate base) start goal

/-- The first crossing can precede a later drop below the goal.
Use `Capacity.FirstTotal.by_deadline` to check an inclusive deadline. -/
theorem timeTo_first (start : Nat) (goal : Rat) :
    Capacity.FirstTotal (total plan base start) goal (timeTo? plan base start goal) :=
  Capacity.firstTotal_spec () plan (evaluate base) start goal

theorem timeTo_spec (start : Nat) (goal : Rat) :
    match timeTo? plan base start goal with
    | none => ∀ d, total plan base start d < goal
    | some d => goal ≤ total plan base start d ∧ ∀ k < d, total plan base start k < goal := by
  have h := timeTo_first plan base start goal
  cases e : timeTo? plan base start goal <;> rw [e] at h <;> exact h

/-- Count ticks satisfying a stat condition on [0,stop). -/
def uptime (stop : Nat) :=
  Capacity.integralBy () plan stop (fun xs => if ok (evaluate base xs) then 1 else 0)

theorem uptime_eq (stop : Nat) :
    uptime plan base ok stop =
      ((List.range stop).filter fun t => ok (value plan base t)).length := by
  rw [uptime,Capacity.integralBy_eq]
  generalize List.range stop = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    change (if ok (value plan base t) then 1 else 0) + _ = _
    split <;> simp [Nat.add_comm]

/-- Check the entire timeline, including the base value after the last expiry. -/
def firstFailure? : Option Nat :=
  Capacity.firstFailure? () plan (fun xs => ok (evaluate base xs))

theorem firstFailure_spec :
    match firstFailure? plan base ok with
    | none => ∀ t, ok (value plan base t) = true
    | some t => ok (value plan base t) = false ∧ ∀ u < t, ok (value plan base u) = true :=
  Capacity.firstFailure_spec () plan (fun xs => ok (evaluate base xs))

/-- The first violation uses absolute ticks, including tick zero and expiry ticks. -/
theorem firstFailure_first :
    Capacity.FirstAt (fun t => ok (value plan base t) = false) (firstFailure? plan base ok) :=
  Capacity.firstFailure_first () plan (fun xs => ok (evaluate base xs))

variable (bases allowed : Interval Rat)

/-- Earliest tick at which some starting stat leaves the allowed closed range.
Include gaps in the schedule and the base stat after the final expiry. -/
def firstRangeFailure? : Option Nat :=
  Capacity.firstFailure? () plan (endpointsPass bases allowed)

theorem firstRangeFailure_spec :
    match firstRangeFailure? plan bases allowed with
    | none => ∀ t x, bases.contains x → allowed.contains (value plan x t)
    | some t =>
        (¬ allowed.contains (value plan bases.first t) ∨
         ¬ allowed.contains (value plan bases.last t)) ∧
        ∀ u < t, ∀ x, bases.contains x → allowed.contains (value plan x u) := by
  have spec := Capacity.firstFailure_spec () plan (endpointsPass bases allowed)
  have ok (t : Nat) : endpointsPass bases allowed (Capacity.activeAt () plan t) ↔
      ∀ x, bases.contains x → allowed.contains (value plan x t) :=
    valueInRange_iff plan bases allowed t
  unfold firstRangeFailure?
  cases h : Capacity.firstFailure? () plan (endpointsPass bases allowed) with
  | none =>
    rw [h] at spec
    exact fun t => (ok t).mp (spec t)
  | some t =>
    rw [h] at spec
    refine ⟨?_,fun u lt => (ok u).mp (spec.2 u lt)⟩
    by_cases a : allowed.contains (value plan bases.first t)
    · right
      intro b
      have yes := (ok t).mpr ((value_range_iff plan bases allowed t).mpr ⟨a,b⟩)
      simp [spec.1] at yes
    exact .inl a

/-- The first tick with a violating base anywhere in the closed interval. -/
theorem firstRangeFailure_first :
    Capacity.FirstAt (fun t => ∃ x, bases.contains x ∧ ¬ allowed.contains (value plan x t))
      (firstRangeFailure? plan bases allowed) := by
  have spec := firstRangeFailure_spec plan bases allowed
  cases h : firstRangeFailure? plan bases allowed with
  | none =>
    rw [h] at spec
    rintro t ⟨x,hx,bad⟩
    exact bad (spec t x hx)
  | some t =>
    rw [h] at spec
    constructor
    · rcases spec.1 with bad | bad
      · exact ⟨bases.first,⟨Rat.le_refl,bases.ordered⟩,bad⟩
      · exact ⟨bases.last,⟨bases.ordered,Rat.le_refl⟩,bad⟩
    · rintro u lt ⟨x,hx,bad⟩
      exact bad (spec.2 u lt x hx)

end Gamelib.TimedEffect
