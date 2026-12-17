/-! Round exact rational values toward either integer endpoint. -/

namespace Gamelib

inductive Rounding where
  | down | up
  deriving Repr, DecidableEq

/-- Floor or ceiling, including for negative inputs. -/
def Rounding.apply (mode : Rounding) (value : Rat) : Int :=
  match mode with
  | .down => value.floor
  | .up => value.ceil

theorem Rounding.apply_mono (mode : Rounding) {x y : Rat} (h : x ≤ y) :
    mode.apply x ≤ mode.apply y := by
  cases mode with
  | down => exact Rat.floor_monotone h
  | up => exact Rat.ceil_le_iff.mpr (Rat.le_trans h Rat.le_ceil)

def Rounding.scale (mode : Rounding) (factor : Rat) (n : Nat) : Int :=
  mode.apply (factor * (n : Rat))

end Gamelib
