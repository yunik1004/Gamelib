import Gamelib.Core.Foundation.Checks

namespace Gamelib

/-- Carry evidence of a validation across API boundaries. -/
abbrev Checked {A : Type} (rule : Check A) := {x : A // rule.test x = true}

def Check.certify {A : Type} (rule : Check A) (x : A)
    (ok : rule.test x = true := by decide) : Checked rule := ⟨x,ok⟩

def Check.validate {A : Type} (rule : Check A) (x : A) : Option (Checked rule) :=
  if h : rule.test x then some ⟨x,h⟩ else none

theorem Check.validate_iff {A : Type} (rule : Check A) (x : A) :
    (rule.validate x).isSome = rule.test x := by
  unfold validate
  split <;> simp_all

/-- A reference is tied to its exact scope as well as its identifier type. -/
abbrev Ref {A : Type} (scope : List A) := {x : A // x ∈ scope}

def reference {A : Type} (scope : List A) (x : A) (present : x ∈ scope := by decide) :
    Ref scope := ⟨x,present⟩

structure Inventory (Item : Type) (capacity : Nat) where
  items : List Item
  fits : items.length ≤ capacity := by decide
  deriving Repr

def Inventory.add {I : Type} {n : Nat} (bag : Inventory I n) (item : I) :
    Option (Inventory I n) :=
  if h : bag.items.length < n then some ⟨item :: bag.items,by simp; omega⟩ else none

theorem Inventory.add_iff {I : Type} {n : Nat} (bag : Inventory I n) (item : I) :
    (bag.add item).isSome = true ↔ bag.items.length < n := by
  unfold add
  split <;> simp_all

end Gamelib
