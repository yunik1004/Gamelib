/-! Convert between an inclusive pairing gap and the delay before emitting a single tap. -/

namespace Gamelib.DoubleTap

/-- Ticks from a short release to its single event if no second tap arrives. -/
def latency : Option Nat → Nat
  | none => 0
  | some n => n+1

/-- Zero latency disables pairing. A one-tick delay pairs releases on the same tick. -/
def gapForLatency : Nat → Option Nat
  | 0 => none
  | n+1 => some n

@[simp] theorem latency_gapForLatency (n : Nat) : latency (gapForLatency n) = n := by
  cases n <;> rfl

@[simp] theorem gapForLatency_latency (gap : Option Nat) : gapForLatency (latency gap) = gap := by
  cases gap <;> rfl

end Gamelib.DoubleTap
