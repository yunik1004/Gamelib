namespace Gamelib

/-- A finite opening schedule followed by an indefinitely repeating growth rule. -/
structure Growth (Value : Type) where
  opening : List Value
  base : Value
  factor : Value

namespace Growth
variable {V : Type} [Mul V] [Pow V Nat] (g : Growth V)

/-- Index zero selects the first entry. Apply rounding separately when the design requires it. -/
def value (index : Nat) : V :=
  match g.opening[index]? with
  | some v => v
  | none => g.base * g.factor ^ (index - g.opening.length)

theorem tail (n : Nat) : g.value (g.opening.length + n) = g.base * g.factor ^ n := by
  simp [value]
end Growth
end Gamelib
