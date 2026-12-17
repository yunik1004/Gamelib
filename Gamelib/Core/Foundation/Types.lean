/-! Tagged identifiers, quantities and closed intervals. -/

namespace Gamelib

/-- A phantom type distinguishes references or units. -/
structure Key (Kind : Type) where
  name : String

structure Quantity (UnitTag : Type) (Scalar : Type := Nat) where
  value : Scalar

/-- Closed bounds for ordered quantities, including times and counts. -/
structure Interval (Time : Type) [LE Time] where
  first : Time
  last : Time
  ordered : first ≤ last

def Interval.contains {T : Type} [LE T] (i : Interval T) (t : T) : Prop :=
  i.first ≤ t ∧ t ≤ i.last

instance {T : Type} [LE T] [DecidableLE T] (i : Interval T) (t : T) :
    Decidable (i.contains t) := by unfold Interval.contains; infer_instance

/-- Evaluate both endpoints in order. Compiled code reuses the first result
when the interval is a singleton. -/
def Interval.mapEndpoints {T A : Type} [LE T] [DecidableEq T] (i : Interval T) (f : T → A) :=
  (f i.first,f i.last)

private def Interval.mapDistinct {T A : Type} [LE T] [DecidableEq T] (i : Interval T) (f : T → A) :=
  let start := f i.first
  (start,if i.first = i.last then start else f i.last)

@[csimp] private theorem Interval.mapEndpoints_fast : @Interval.mapEndpoints = @Interval.mapDistinct := by
  funext T A le eq i f
  by_cases h : i.first = i.last <;> simp [mapEndpoints,mapDistinct,h]

variable {U A : Type}

-- Phantom tags carry no runtime data and need no instances of their own.
instance : Hashable (Key U) := ⟨fun k => hash k.name⟩
instance [Hashable A] : Hashable (Quantity U A) := ⟨fun q => hash q.value⟩

instance : DecidableEq (Key U)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) (by simp)

instance [DecidableEq A] : DecidableEq (Quantity U A)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) (by simp)

instance : Repr (Key U) where
  reprPrec k _ := "{ name := " ++ repr k.name ++ " }"

instance [Repr A] : Repr (Quantity U A) where
  reprPrec q _ := "{ value := " ++ repr q.value ++ " }"

instance [Add A] : Add (Quantity U A) := ⟨fun a b => ⟨a.value + b.value⟩⟩
instance [LE A] : LE (Quantity U A) := ⟨fun a b => a.value ≤ b.value⟩
instance [LE A] [DecidableLE A] : DecidableLE (Quantity U A) :=
  fun a b => inferInstanceAs (Decidable (a.value ≤ b.value))

end Gamelib
