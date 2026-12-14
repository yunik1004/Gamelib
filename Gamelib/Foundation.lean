namespace Gamelib

/-- A phantom type distinguishes references or units. -/
structure Key (Kind : Type) where
  name : String
  deriving DecidableEq, Repr

structure Quantity (UnitTag : Type) (Scalar : Type := Nat) where
  value : Scalar
  deriving DecidableEq, Repr

variable {U A : Type}

instance [Add A] : Add (Quantity U A) := ⟨fun a b => ⟨a.value + b.value⟩⟩
instance [LE A] : LE (Quantity U A) := ⟨fun a b => a.value ≤ b.value⟩
instance [LE A] [DecidableLE A] : DecidableLE (Quantity U A) :=
  fun a b => inferInstanceAs (Decidable (a.value ≤ b.value))

structure Property (Subject Value : Type) where
  name : String
  read : Subject → Value

structure Requirement (Subject : Type) where
  label : String
  holds : Subject → Prop

def Requirement.both (a b : Requirement A) : Requirement A :=
  ⟨a.label ++ " ∧ " ++ b.label, fun x => a.holds x ∧ b.holds x⟩

def Requirement.when (condition : A → Prop) (r : Requirement A) : Requirement A :=
  ⟨r.label, fun x => condition x → r.holds x⟩

def Property.satisfies {V : Type} (p : Property A V) (test : V → Prop) : Requirement A :=
  ⟨p.name, fun x => test (p.read x)⟩

structure Check (Subject : Type) where
  message : String
  test : Subject → Bool

def Requirement.toCheck (r : Requirement A) [DecidablePred r.holds] : Check A :=
  ⟨r.label, fun x => decide (r.holds x)⟩

theorem Requirement.check_iff (r : Requirement A) [DecidablePred r.holds] (x : A) :
    r.toCheck.test x = true ↔ r.holds x := by simp [toCheck]

end Gamelib
