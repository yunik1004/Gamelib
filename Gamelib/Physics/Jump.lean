import Gamelib.Core.Foundation.Types
import Gamelib.Core.Threshold.Basic

namespace Gamelib.Motion

/-- Vertical motion in integer units. Move first, then subtract gravity each tick. -/
structure Jump where
  launch : Int
  gravity : Nat
  deriving Repr

namespace Jump
variable (j : Jump)

/-- Vertical displacement during the step from tick n to n + 1. -/
def velocity (n : Nat) : Int := j.launch - j.gravity * (n : Int)

/-- Height relative to takeoff. Positive values point up. -/
def height (n : Nat) : Int :=
  let t : Int := n
  t * j.launch - j.gravity * (t * (t - 1) / 2)

theorem height_step (n : Nat) : j.height (n+1) = j.height n + j.velocity n := by
  have h : ((n : Int)+1) * (n+1-1) = n * ((n : Int)-1) + 2*n := by grind
  simp only [height,velocity,Int.natCast_add,Int.natCast_one,h]
  rw [show ((n : Int) * (n-1) + 2*n) / 2 = n * ((n : Int)-1) / 2 + n by omega]
  grind

theorem velocity_le {a b : Nat} (h : a ≤ b) : j.velocity b ≤ j.velocity a := by
  have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg j.gravity)
  unfold velocity
  omega

/-- Earliest highest tick from takeoff through the deadline, including both endpoints. -/
def apex (deadline : Nat) : Nat :=
  Threshold.least (fun n => deadline ≤ n || j.velocity n ≤ 0) deadline

theorem apex_spec (deadline : Nat) :
    j.apex deadline ≤ deadline ∧
    ∀ t ≤ deadline, j.height t ≤ j.height (j.apex deadline) ∧
      (t < j.apex deadline → j.height t < j.height (j.apex deadline)) := by
  let p := j.apex deadline
  have spec : (deadline ≤ p ∨ j.velocity p ≤ 0) ∧
      ∀ n, deadline ≤ n ∨ j.velocity n ≤ 0 → p ≤ n :=
    Threshold.least_spec (fun n => deadline ≤ n || j.velocity n ≤ 0)
      (fun n => deadline ≤ n ∨ j.velocity n ≤ 0) (by simp)
      (by intro a b ha hab; have := j.velocity_le hab; omega) deadline (by omega)
  refine ⟨spec.2 deadline (by omega),?_⟩
  intro t ht
  change j.height t ≤ j.height p ∧ (t < p → j.height t < j.height p)
  by_cases before : t < p
  · have rise : ∀ k < p, j.height k < j.height (k+1) := by
      intro k hk
      have := spec.2 k
      rw [height_step]
      omega
    have up : ∀ n, t < n → n ≤ p → j.height t < j.height n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro lt le
        have := rise n (by omega)
        by_cases eq : t = n
        · rwa [eq]
        · exact Int.lt_trans (ih (by omega) (by omega)) this
    have := up p before (by omega)
    omega
  · refine ⟨?_,by omega⟩
    have le : p ≤ t := by omega
    clear before
    induction le with
    | refl => exact Int.le_refl _
    | @step n hn ih =>
      have hp : p ≤ n := hn
      have := j.velocity_le hn
      have := ih (by omega)
      rw [height_step]
      omega

/-- Strict clearance below a flat ceiling over the entire flight interval. -/
def clears (bodyHeight : Nat) (ceiling : Int) (deadline : Nat) : Bool :=
  j.height (j.apex deadline) + bodyHeight < ceiling

theorem clears_iff (bodyHeight : Nat) (ceiling : Int) (deadline : Nat) :
    j.clears bodyHeight ceiling deadline ↔
      ∀ t ≤ deadline, j.height t + bodyHeight < ceiling := by
  simp only [clears,decide_eq_true_eq]
  obtain ⟨le,peak⟩ := j.apex_spec deadline
  constructor
  · intro h t ht
    have := (peak t ht).1
    omega
  · exact fun h => h _ le

private def past (y : Int) (n : Nat) : Prop := j.velocity n < 0 ∧ j.height (n+1) ≤ y

private theorem past_mono (y : Int) {a b : Nat} (h : j.past y a) (le : a ≤ b) :
    j.past y b := by
  induction le with
  | refl => exact h
  | @step b _ ih =>
    have : j.velocity (b+1) ≤ j.velocity b := j.velocity_le (Nat.le_succ b)
    unfold past at *
    change j.velocity (b+1) < 0 ∧ j.height (b+1+1) ≤ y
    rw [height_step (n := b+1)]
    omega

/-- The feet descend from strictly above the platform to its top or below it. -/
def crosses (y : Int) (tick : Nat) : Prop :=
  0 < tick ∧ y < j.height (tick-1) ∧ j.height tick ≤ y

/-- On descent a higher surface cannot be crossed later than a lower surface. -/
theorem crossing_order {low high : Int} {a b : Nat} (h : low ≤ high)
    (upper : j.crosses high a) (lower : j.crosses low b) : a ≤ b := by
  obtain ⟨ha,above,_⟩ := upper
  obtain ⟨hb,start,finish⟩ := lower
  have step := j.height_step (b-1)
  rw [show b-1+1 = b by omega] at step
  have hit : j.past low (b-1) := by
    unfold past
    rw [show b-1+1 = b by omega]
    omega
  apply Nat.le_of_not_gt
  intro gt
  have late := (j.past_mono low hit (show b-1 ≤ a-2 by omega)).2
  rw [show a-2+1 = a-1 by omega] at late
  omega

/-- First downward crossing through the inclusive deadline. Ignore contact on ascent. -/
def crossing? (y : Int) (deadline : Nat) : Option Nat := do
  let n ← Threshold.find? (fun n => j.velocity n < 0 && j.height (n+1) ≤ y) (deadline-1)
  if n < deadline ∧ y < j.height n then some (n+1) else none

theorem crossing_iff (y : Int) (deadline tick : Nat) :
    j.crossing? y deadline = some tick ↔ tick ≤ deadline ∧ j.crosses y tick := by
  have spec := Threshold.find_spec (fun n => j.velocity n < 0 && j.height (n+1) ≤ y)
    (j.past y) (by intro n; simp [past]) (j.past_mono y) (deadline-1)
  unfold crossing?
  cases eq : Threshold.find? _ _ <;> rw [eq] at spec
  · simp only [Option.bind_eq_bind,Option.bind,reduceCtorEq,false_iff]
    rintro ⟨le,pos,above,below⟩
    have e : tick-1+1 = tick := by omega
    apply spec (tick-1) (by omega)
    have := j.height_step (tick-1)
    rw [e] at this
    unfold past
    rw [e]
    omega
  · rename_i n
    obtain ⟨hit,_,first⟩ := spec
    simp
    constructor
    · rintro ⟨⟨lt,above⟩,rfl⟩
      exact ⟨lt, Nat.succ_pos _, above, hit.2⟩
    · rintro ⟨le,pos,above,below⟩
      have e : tick-1+1 = tick := by omega
      have step := j.height_step (tick-1)
      rw [e] at step
      have bound := first (tick-1) (by unfold past; rw [e]; omega)
      have same : n = tick-1 := by
        apply Classical.byContradiction
        intro ne
        have late := (j.past_mono y hit (show n ≤ tick-2 by omega)).2
        rw [show tick-2+1 = tick-1 by omega] at late
        omega
      subst n
      exact ⟨⟨by omega,above⟩,e⟩

/-- All constant horizontal speeds that put the foot point on the closed span
at the crossing tick. The span uses offsets from the takeoff position. -/
def speeds? (y : Int) (span : Interval Int) (deadline : Nat) : Option (Interval Int) := do
  let t ← j.crossing? y deadline
  let lo := -(-span.first / (t : Int))
  let hi := span.last / (t : Int)
  if h : lo ≤ hi then some ⟨lo,hi,h⟩ else none

theorem speeds_iff (y : Int) (span : Interval Int) (deadline : Nat) (speed : Int) :
    (∃ speeds, j.speeds? y span deadline = some speeds ∧ speeds.contains speed) ↔
      ∃ tick ≤ deadline, j.crosses y tick ∧ span.contains (speed * tick) := by
  simp only [← and_assoc, ← crossing_iff]
  unfold speeds?
  cases eq : j.crossing? y deadline with
  | none => simp
  | some t =>
    have pos : (0 : Int) < t := by exact_mod_cast ((j.crossing_iff ..).mp eq).2.1
    have left : -(-span.first / (t : Int)) ≤ speed ↔ span.first ≤ speed * t := by
      rw [← Int.neg_le_neg_iff,Int.neg_neg,Int.le_ediv_iff_mul_le pos,Int.neg_mul,
        Int.neg_le_neg_iff]
    simp [Interval.contains]
    rw [← left, ← Int.le_ediv_iff_mul_le pos]
    constructor
    · rintro ⟨_,⟨_,rfl⟩,ok⟩
      exact ok
    · rintro ⟨lo,hi⟩
      exact ⟨_,⟨Int.le_trans lo hi,rfl⟩,lo,hi⟩

end Jump
end Gamelib.Motion
