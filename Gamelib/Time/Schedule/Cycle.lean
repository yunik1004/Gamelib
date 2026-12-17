/-! Count occurrences of a periodic event from its first tick. -/

namespace Gamelib

structure Cycle where
  first : Nat
  period : Nat
  positive : period > 0 := by decide

def Cycle.due (c : Cycle) (index : Nat) := c.first + index * c.period
def Cycle.count (c : Cycle) (time : Nat) :=
  if time < c.first then 0 else (time - c.first) / c.period + 1

theorem Cycle.later (c : Cycle) (n : Nat) : c.due n < c.due (n+1) := by
  have := c.positive
  simp [due,Nat.succ_mul]
  omega

end Gamelib
