import Gamelib.Time.TimedModifier.Counts
import Gamelib.Time.TimedModifier.Peak

/-! Relate admission and active counts to peak demand. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

variable (rule : K → Rule)

/-- All limited groups must have enough slots for their original requests.
Stacking and replacement policies impose no capacity requirement. -/
theorem noBlocks_iff (requests : List (TimedEffect K A)) :
    (audit rule requests).noBlocks ↔
      ∀ k n, rule k = .limit n → requiredLimit requests k ≤ n := by
  simp only [noBlocks_iff_demand,requiredLimit_le_iff]

/-- A limit preserves the requested count at every tick exactly when it covers peak demand. -/
theorem count_eq_demand_iff (requests : List (TimedEffect K A)) (k : K) (n : Nat)
    (lim : rule k = .limit n) :
    (∀ t, count (compile rule requests) k t = demand requests k t) ↔
      requiredLimit requests k ≤ n := by
  rw [requiredLimit_le_iff]
  constructor
  · intro h t
    rw [← h t]
    exact count_limit rule requests k n lim t
  · intro fits t
    apply count_eq_demand rule requests k (by simp [lim]) _ t
    intro m hm
    rw [lim] at hm
    cases hm
    exact fits

end Gamelib.TimedEffect
