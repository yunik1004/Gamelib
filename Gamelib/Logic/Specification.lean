import Gamelib.Simulation.Dynamics
namespace Gamelib

structure Specification (Design : Type) where
  intent : String
  requirements : List (Requirement Design)
  review : List String := []

def Specification.Valid {D : Type} (spec : Specification D) (d : D) : Prop :=
  ∀ r ∈ spec.requirements, r.holds d

def objective {S A E : Type} (p : S → Prop) : Requirement (System S A E) :=
  ⟨"목표 달성 가능", fun m => ∃ s, m.Reachable s ∧ p s⟩

def invariant {S A E : Type} (p : S → Prop) : Requirement (System S A E) :=
  ⟨"상태 불변식", fun m => ∀ s, m.Reachable s → p s⟩

/-- Relational designs allow multiple outcomes or continuous time. History may be a function, a finite log or an infinite stream. -/
structure Rulebook (Design History : Type) where
  possible : Design → History → Prop
  obligations : List (String × (Design → History → Prop))
  review : List String := []

def Rulebook.Valid {D H : Type} (r : Rulebook D H) (d : D) : Prop :=
  (∃ h, r.possible d h) ∧
  ∀ h, r.possible d h → ∀ rule ∈ r.obligations, rule.2 d h

end Gamelib
