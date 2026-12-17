namespace Gamelib.Particle

/-- How many copies fit alongside a fixed load. A maximum of
zero means the fixed load fits but one copy would exceed the budget. -/
inductive CopyLimit where
  | infeasible
  | maximum (copies : Nat)
  | unlimited
  deriving Repr, DecidableEq

def CopyLimit.allows (limit : CopyLimit) (n : Nat) : Bool :=
  match limit with
  | .infeasible => false
  | .maximum k => n ≤ k
  | .unlimited => true

/-- Fit identical copies beside a fixed load. -/
def CopyLimit.ofLoads (baseLoad unitLoad budget : Nat) : CopyLimit :=
  if budget < baseLoad then .infeasible
  else if unitLoad = 0 then .unlimited
  else .maximum ((budget-baseLoad) / unitLoad)

theorem CopyLimit.ofLoads_iff (baseLoad unitLoad budget n : Nat) :
  (CopyLimit.ofLoads baseLoad unitLoad budget).allows n ↔
    baseLoad + n * unitLoad ≤ budget := by
  unfold CopyLimit.ofLoads
  split
  · simp [CopyLimit.allows]; omega
  split
  next zero => simp [CopyLimit.allows,zero]; omega
  next pos =>
    simp only [CopyLimit.allows,decide_eq_true_eq,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)]
    omega

end Gamelib.Particle
