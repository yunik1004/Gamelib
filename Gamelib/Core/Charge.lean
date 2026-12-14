namespace Gamelib

/-- A total cost that starts at zero and never decreases with quantity. -/
structure Charge where
  cost : Nat → Nat
  zero : cost 0 = 0
  mono : ∀ {a b}, a ≤ b → cost a ≤ cost b

namespace Charge

def linear (price : Nat) : Charge :=
  ⟨(· * price),Nat.zero_mul _,fun {_ _} h => Nat.mul_le_mul_right _ h⟩

/-- A one-time fee for any positive quantity. -/
def fixed (fee : Nat) : Charge where
  cost n := if n = 0 then 0 else fee
  zero := rfl
  mono := by intros; split <;> split <;> omega

def add (a b : Charge) : Charge where
  cost n := a.cost n + b.cost n
  zero := by simp [a.zero,b.zero]
  mono := fun {_ _} h => Nat.add_le_add (a.mono h) (b.mono h)

/-- Charge for each started block, including an incomplete last block. -/
def blocks (width price : Nat) (positive : 0 < width := by decide) : Charge where
  cost n := ((n + width - 1) / width) * price
  zero := by rw [Nat.div_eq_of_lt (by omega),Nat.zero_mul]
  mono := by
    intro a b h
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

private def subtotal (fallback : Nat) : List (Nat × Nat) → Nat → Nat
  | [], n => n * fallback
  | (width,price)::rest, n =>
    min n width * price + subtotal fallback rest (n-width)

/-- Each pair specifies the number of units in one tier and its unit price.
Any units after the last tier use the fallback price. -/
def tiered (tiers : List (Nat × Nat)) (fallback : Nat) : Charge where
  cost := subtotal fallback tiers
  zero := by
    induction tiers with
    | nil => simp [subtotal]
    | cons t rest ih => simp [subtotal,ih]
  mono := by
    intro a b h
    induction tiers generalizing a b with
    | nil => exact Nat.mul_le_mul_right _ h
    | cons t rest ih =>
      obtain ⟨width,price⟩ := t
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : min a width ≤ min b width))
        (ih (Nat.sub_le_sub_right h width))

end Charge
end Gamelib
