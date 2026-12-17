import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Compact
import Gamelib.Core.Tickets.Count

/-! Repeat a stochastic transition and prove invariants over the resulting distribution. -/

namespace Gamelib.Distribution

variable {A : Type}

def evolve [DecidableEq A] (d : Distribution A) (step : A → Distribution A) (ticks : Nat) :=
  Nat.repeat (fun current : Distribution A => (current.bind step).compact) ticks d

/-- Continue from an intermediate distribution without changing row order or weights. -/
theorem evolve_add [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (ticks extra : Nat) :
    d.evolve step (ticks + extra) = (d.evolve step ticks).evolve step extra := by
  induction extra with
  | zero => rfl
  | succ n ih =>
    unfold evolve at *
    rw [Nat.add_succ, Nat.repeat.eq_2, ih, Nat.repeat.eq_2]

private theorem eq_of_rows {x y : Distribution A} (h : x.entries = y.entries) : x = y := by
  cases x
  cases y
  simpa only [Distribution.mk.injEq] using h

/-- Once the same ordered rows recur, skip whole periods and run only the remaining ticks. -/
theorem evolve_add_of_periodic [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (ticks period extra : Nat) (pos : 0 < period)
    (cycle : (d.evolve step (ticks+period)).entries = (d.evolve step ticks).entries) :
    d.evolve step (ticks + extra) = d.evolve step (ticks + extra % period) := by
  have same := eq_of_rows cycle
  induction extra using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < period
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), ← ih (n-period) (by omega),
        show ticks + n = ticks + period + (n-period) by omega,
        evolve_add, same, ← evolve_add]

/-- If two consecutive rounds have identical ordered rows, every later round
has exactly those rows. Equal expectations alone do not suffice. -/
theorem evolve_add_of_stable [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (ticks extra : Nat)
    (stable : (d.evolve step (ticks+1)).entries = (d.evolve step ticks).entries) :
    d.evolve step (ticks + extra) = d.evolve step ticks := by
  simpa [Nat.mod_one] using d.evolve_add_of_periodic step ticks 1 extra (by decide) stable

namespace Internal

/-- Check ordered ticket weights and outcomes without building a pair comparator. -/
def sameRows [DecidableEq A] : List (A × Nat) → List (A × Nat) → Bool
  | [], [] => true
  | (a,n)::xs, (b,m)::ys => n == m && decide (a = b) && sameRows xs ys
  | _, _ => false

theorem sameRows_iff [DecidableEq A] (xs ys : List (A × Nat)) :
    sameRows xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameRows]
  | cons x xs ih =>
    cases ys <;> simp [sameRows, ih, and_comm, Prod.ext_iff]

end Internal

open Internal in
-- Brent's cycle search keeps one checkpoint. Double the window after each
-- miss at its boundary. The distance to a matching checkpoint is a period.
private def scan (step : A → Distribution A) [DecidableEq A]
    (merge : Distribution A → Distribution A)
    (checkpoint current : Distribution A) (distance window : Nat) : Nat → Distribution A
  | 0 => current
  | n+1 =>
    let next := merge (current.bind step)
    if n == 0 then next
    else if sameRows next.entries checkpoint.entries then
      Nat.repeat (fun d : Distribution A => merge (d.bind step)) (n % (distance+1)) next
    else if distance+1 == window then
      scan step merge next next 0 (2*window) n
    else scan step merge checkpoint next (distance+1) window n

private theorem scan_eq [DecidableEq A] (step : A → Distribution A)
    (checkpoint current : Distribution A) (distance window n : Nat)
    (atCurrent : checkpoint.evolve step distance = current) :
    scan step compact checkpoint current distance window n = current.evolve step n := by
  induction n generalizing checkpoint current distance window with
  | zero => rfl
  | succ n ih =>
    have advance : checkpoint.evolve step (distance+1) = (current.bind step).compact := by
      rw [evolve_add, atCurrent]
      rfl
    rw [scan, Nat.add_comm n 1, evolve_add]
    split
    · rename_i last
      simp only [beq_iff_eq] at last
      subst n
      rfl
    split
    · rename_i cycle
      have same := eq_of_rows ((Internal.sameRows_iff _ _).mp cycle)
      have reduce := checkpoint.evolve_add_of_periodic step 0 (distance+1) n
        (Nat.succ_pos _) (by rw [Nat.zero_add, advance, same]; rfl)
      simp only [Nat.zero_add] at reduce
      change (current.bind step).compact.evolve step _ = (current.bind step).compact.evolve step _
      rw [same, reduce]
    · split
      · exact ih _ _ _ _ rfl
      · exact ih _ _ _ _ advance

/-- Run the cycle search with a compactor that preserves the exact ordered rows. -/
def Internal.evolveWith [DecidableEq A] (merge : Distribution A → Distribution A)
    (_valid : ∀ x, merge x = x.compact) (d : Distribution A) (step : A → Distribution A)
    (ticks : Nat) := scan step merge d d 0 1 ticks

theorem Internal.evolveWith_eq [DecidableEq A] (merge : Distribution A → Distribution A)
    (valid : ∀ x, merge x = x.compact) (d : Distribution A) (step : A → Distribution A)
    (ticks : Nat) : Internal.evolveWith merge valid d step ticks = d.evolve step ticks := by
  unfold Internal.evolveWith
  rw [show merge = compact from funext valid]
  exact scan_eq step d d 0 1 ticks rfl

private def evolveCycles [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (ticks : Nat) := scan step compact d d 0 1 ticks

@[csimp] private theorem evolve_eq : @evolve = @evolveCycles := by
  funext A inst d step ticks
  exact (scan_eq step d d 0 1 ticks rfl).symm

/-- Propagate an invariant that may depend on the number of transitions taken. -/
theorem evolve_preserves [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (inv : Nat → A → Prop) (start : ∀ x ∈ d.entries.map Prod.fst, inv 0 x)
    (next : ∀ n x, inv n x → ∀ y ∈ (step x).entries.map Prod.fst, inv (n+1) y)
    (ticks : Nat) : ∀ y ∈ (d.evolve step ticks).entries.map Prod.fst, inv ticks y := by
  induction ticks with
  | zero => exact start
  | succ n ih =>
    intro y mem
    rw [evolve,Nat.repeat.eq_2] at mem
    obtain ⟨x,hx,hy⟩ := bind_mem _ step (compact_subset _ mem)
    exact next n x (ih x hx) y hy

/-- Evaluate a terminal score by averaging it one transition at a time. -/
theorem expectation_evolve [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (ticks : Nat) (score : A → Rat) :
    (d.evolve step ticks).expectation score =
      d.expectation (Nat.repeat (fun value a => (step a).expectation value) ticks score) := by
  let back := fun (value : A → Rat) a => (step a).expectation value
  have shift (n : Nat) : ∀ s, Nat.repeat back n (back s) = back (Nat.repeat back n s) := by
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [Nat.repeat.eq_2,ih,Nat.repeat.eq_2]
  unfold evolve
  induction ticks generalizing score with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2,expectation_compact,expectation_bind,ih,shift,Nat.repeat.eq_2 back]

section Projection
variable {B : Type} [DecidableEq A] [DecidableEq B]

/-- Run a smaller state model when one transition gives the same expected
score for every observation of the projected state. This preserves scores,
even when several original states map to one outcome with different tickets. -/
theorem expectation_evolve_project (d : Distribution A) (step : A → Distribution A)
    (project : A → B) (next : B → Distribution B)
    (commute : ∀ a score, (step a).expectation (fun x => score (project x)) =
      (next (project a)).expectation score) (ticks : Nat) (score : B → Rat) :
    (d.evolve step ticks).expectation (fun x => score (project x)) =
      ((d.map project).evolve next ticks).expectation score := by
  rw [expectation_evolve, expectation_evolve, expectation_map]
  apply congrArg d.expectation
  induction ticks with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2, Nat.repeat.eq_2, ih]
    exact funext fun a => commute a _

/-- Project a known starting state before running the reduced process. -/
theorem expectation_evolve_project_certain (start : A) (step : A → Distribution A)
    (project : A → B) (next : B → Distribution B)
    (commute : ∀ a score, (step a).expectation (fun x => score (project x)) =
      (next (project a)).expectation score) (ticks : Nat) (score : B → Rat) :
    ((Distribution.certain start).evolve step ticks).expectation (fun x => score (project x)) =
      ((Distribution.certain (project start)).evolve next ticks).expectation score :=
  expectation_evolve_project (.certain start) step project next commute ticks score

/-- Every event determined by the projected state has the same probability
in both processes. The initial distribution may include repeated states. -/
theorem probability_evolve_project (d : Distribution A) (step : A → Distribution A)
    (project : A → B) (next : B → Distribution B)
    (commute : ∀ a score, (step a).expectation (fun x => score (project x)) =
      (next (project a)).expectation score) (ticks : Nat) (event : B → Bool) :
    (d.evolve step ticks).probability (fun x => event (project x)) =
      ((d.map project).evolve next ticks).probability event :=
  expectation_evolve_project d step project next commute ticks (fun b => if event b then 1 else 0)

end Projection

/-- A score preserved in expectation by each step keeps its initial mean
after any fixed number of transitions. -/
theorem expectation_evolve_of_step [DecidableEq A] (d : Distribution A)
    (step : A → Distribution A) (score : A → Rat)
    (preserves : ∀ a, (step a).expectation score = score a) (ticks : Nat) :
    (d.evolve step ticks).expectation score = d.expectation score := by
  rw [expectation_evolve]
  congr 1
  induction ticks with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2,ih]
    exact funext preserves

/-- A reachable state and a possible draw from it give a reachable successor.
Zero-weight entries do not count as witnesses. -/
theorem evolve_step_pos [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (n : Nat) {a b : A} (atA : 0 < (d.evolve step n).probability (· == a))
    (draw : 0 < (step a).probability (· == b)) :
    0 < (d.evolve step (n+1)).probability (· == b) := by
  let p := (step a).probability (· == b)
  let current := d.evolve step n
  have le := current.expectation_mono
    (f := fun x => p * (if x == a then 1 else 0))
    (g := fun x => (step x).probability (· == b)) (by
      intro x _
      by_cases same : x = a
      · subst x
        simp [p]
      · simpa [same] using ((step x).probability_bounds (· == b)).1)
  rw [expectation_mul_const] at le
  have pos : 0 < p * current.probability (· == a) := Rat.mul_pos draw atA
  rw [evolve,Nat.repeat.eq_2,probability_compact,probability_bind]
  exact Rat.not_le.mp (fun bad => Rat.not_le.mpr pos (Rat.le_trans le bad))

end Gamelib.Distribution
