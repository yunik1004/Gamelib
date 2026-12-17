import Gamelib.Time.TimedModifier.Basic
import Gamelib.Core.Modifier.Basic

/-! Read a modified stat at one tick for a single base or a closed range of bases. -/

namespace Gamelib.TimedEffect

variable {K : Type}

/-- Apply active effects to a base stat in list order. -/
def evaluate (base : Rat) (xs : List (TimedEffect K (List Modifier))) :=
  Modifier.runGroups base (·.payload) xs

variable (plan : Plan K (List Modifier)) (base : Rat)

/-- Recompute from the base in admission order, including each active stack. -/
def value (t : Nat) := evaluate base (active plan t)

variable (bases allowed : Interval Rat)

/-- Checking the two endpoint results covers all possible starting stats. -/
theorem value_range_iff (t : Nat) :
    (∀ x, bases.contains x → allowed.contains (value plan x t)) ↔
      allowed.contains (value plan bases.first t) ∧ allowed.contains (value plan bases.last t) := by
  simp only [value,evaluate,Modifier.runGroups_eq]
  exact Modifier.run_range_iff _ _ _

/-- Test the active effects against both endpoints, skipping the second evaluation
if the first fails or the base interval has only one value. -/
def endpointsPass (bases allowed : Interval Rat) (xs : List (TimedEffect K (List Modifier))) :=
  decide (allowed.contains (evaluate bases.first xs)) &&
    (decide (bases.first = bases.last) || decide (allowed.contains (evaluate bases.last xs)))

/-- Check every base in the closed interval with one scan of the plan. -/
def valueInRange (t : Nat) := endpointsPass bases allowed (active plan t)

theorem valueInRange_iff (t : Nat) :
    valueInRange plan bases allowed t ↔
      ∀ x, bases.contains x → allowed.contains (value plan x t) := by
  rw [value_range_iff]
  by_cases h : bases.first = bases.last <;> simp [valueInRange,endpointsPass,value,h]

end Gamelib.TimedEffect
