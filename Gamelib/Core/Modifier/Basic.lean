import Gamelib.Core.Rounding
import Gamelib.Core.Foundation.Types

/-! Apply ordered stat changes and check closed ranges of starting values. -/

namespace Gamelib

/-- An ordered change to a scalar stat. Only explicit rounding discards fractions. -/
inductive Modifier where
  | add (amount : Rat)
  | multiply (factor : Rat)
  | set (value : Rat)
  | atLeast (low : Rat)
  | atMost (high : Rat)
  | round (mode : Rounding)
  deriving Repr, DecidableEq

namespace Modifier

def apply : Modifier → Rat → Rat
  | .add a, x => x + a
  | .multiply a, x => x * a
  | .set a, _ => a
  | .atLeast a, x => max a x
  | .atMost a, x => min a x
  | .round mode, x => mode.apply x

def run (base : Rat) : List Modifier → Rat
  | [] => base
  | m :: ms => run (m.apply base) ms

theorem run_append (x : Rat) (ms ns : List Modifier) :
    run x (ms ++ ns) = run (run x ms) ns := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => exact ih _

private def Between (a b x : Rat) := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

private theorem step (m : Modifier) {a b x : Rat} (lo : a ≤ x) (hi : x ≤ b) :
    Between (m.apply a) (m.apply b) (m.apply x) := by
  cases m with
  | add _ => exact Or.inl ⟨Rat.add_le_add_right.mpr lo,Rat.add_le_add_right.mpr hi⟩
  | multiply f =>
    rcases (Rat.le_total : 0 ≤ f ∨ f ≤ 0) with pos | neg
    · exact Or.inl ⟨Rat.mul_le_mul_of_nonneg_right lo pos,Rat.mul_le_mul_of_nonneg_right hi pos⟩
    have rev {y z : Rat} (le : y ≤ z) : z * f ≤ y * f := by
      apply Rat.neg_le_neg_iff.mp
      rw [← Rat.mul_neg,← Rat.mul_neg]
      exact Rat.mul_le_mul_of_nonneg_right le (by grind)
    exact Or.inr ⟨rev hi,rev lo⟩
  | set _ => exact Or.inl ⟨Rat.le_refl,Rat.le_refl⟩
  | atLeast _ => left; simp only [apply]; grind
  | atMost _ => left; simp only [apply]; grind
  | round mode =>
    exact Or.inl ⟨Rat.intCast_le_intCast.mpr (mode.apply_mono lo),
      Rat.intCast_le_intCast.mpr (mode.apply_mono hi)⟩

private theorem between (ms : List Modifier) {a b x : Rat} (h : Between a b x) :
    Between (run a ms) (run b ms) (run x ms) := by
  induction ms generalizing a b x with
  | nil => exact h
  | cons m ms ih =>
    apply ih
    rcases h with h | h
    · exact step m h.1 h.2
    exact (step m h.1 h.2).symm

/-- Negative multipliers can exchange the two extremes. -/
theorem run_between (ms : List Modifier) {a b x : Rat} (lo : a ≤ x) (hi : x ≤ b) :
    (run a ms ≤ run x ms ∧ run x ms ≤ run b ms) ∨
    (run b ms ≤ run x ms ∧ run x ms ≤ run a ms) :=
  between ms (Or.inl ⟨lo,hi⟩)

/-- Apply each source's changes in order without building a combined list. -/
def runGroups {α : Type} (base : Rat) (changes : α → List Modifier) (xs : List α) :=
  xs.foldl (fun x source => run x (changes source)) base

theorem runGroups_eq {α : Type} (base : Rat) (changes : α → List Modifier) (xs : List α) :
    runGroups base changes xs = run base (xs.flatMap changes) := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,run_append,← ih]
    rfl

/-- A closed output range covers all starting values exactly when it covers
both endpoint results. Rounding can leave gaps between those results. -/
theorem run_range_iff (ms : List Modifier) (bases allowed : Interval Rat) :
    (∀ x, bases.contains x → allowed.contains (run x ms)) ↔
      allowed.contains (run bases.first ms) ∧ allowed.contains (run bases.last ms) := by
  constructor
  · intro all
    exact ⟨all _ ⟨Rat.le_refl,bases.ordered⟩,all _ ⟨bases.ordered,Rat.le_refl⟩⟩
  · rintro ⟨a,b⟩ x h
    rcases run_between ms h.1 h.2 with fwd | rev
    · exact ⟨Rat.le_trans a.1 fwd.1,Rat.le_trans fwd.2 b.2⟩
    exact ⟨Rat.le_trans b.1 rev.1,Rat.le_trans rev.2 a.2⟩

end Modifier
end Gamelib
