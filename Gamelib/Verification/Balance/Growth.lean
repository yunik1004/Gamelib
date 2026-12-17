import Gamelib.Core.NatRange
import Gamelib.Core.Growth

/-! Locate the first reward decrease or increase above a fixed limit. -/

namespace Gamelib

/-- Return the first level that decreasing rewards or an excessive jump would break. -/
def Growth.firstJump (g : Growth Nat) (maxIncrease lastLevel : Nat) : Option Nat :=
  (NatRange.find? (fun n =>
    g.value (n+1) < g.value n || g.value n + maxIncrease < g.value (n+1)) 0 lastLevel).map (· + 1)

theorem Growth.firstJump_iff (g : Growth Nat) (cap last : Nat) :
    g.firstJump cap last = none ↔
    ∀ n < last, g.value n ≤ g.value (n+1) ∧ g.value (n+1) ≤ g.value n + cap := by
  simp [firstJump,NatRange.find_zero_eq,List.find?_eq_none]

/-- The destination of the first invalid step, with all earlier steps in bounds. -/
theorem Growth.firstJump_eq_some_iff (g : Growth Nat) (cap last n : Nat) :
    g.firstJump cap last = some (n + 1) ↔
    (g.value (n+1) < g.value n ∨ g.value n + cap < g.value (n+1)) ∧ n < last ∧
    ∀ k < n, g.value k ≤ g.value (k+1) ∧ g.value (k+1) ≤ g.value k + cap := by
  simp [firstJump,NatRange.find_zero_eq,Option.map_eq_some_iff,List.find?_range_eq_some]

end Gamelib
