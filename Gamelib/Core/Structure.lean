import Gamelib.Core.Foundation.Checks
namespace Gamelib

structure Entity (Id Kind : Type) where
  id : Id
  kind : Kind
  deriving Repr

/-- The owner and component payload have independent types. -/
structure Component (Owner Data : Type) where
  owner : Owner
  data : Data

structure Relation (Source Target : Type) where
  name : String
  related : Source → Target → Prop

variable {A B C : Type}

def Relation.thenVia (r : Relation A B) (s : Relation B C) : Relation A C :=
  ⟨r.name ++ " / " ++ s.name, fun x z => ∃ y, r.related x y ∧ s.related y z⟩

def Relation.requires (r : Relation A B) (target : Requirement B) : Requirement A :=
  ⟨r.name ++ " / " ++ target.label, fun x => ∃ y, r.related x y ∧ target.holds y⟩

/-- Search for a witness among the supplied candidates. -/
def Relation.among (r : Relation A B) (targets : List B) (target : Requirement B) :
    Requirement A :=
  ⟨r.name ++ " / " ++ target.label, fun x => ∃ y ∈ targets, r.related x y ∧ target.holds y⟩

theorem Relation.requires_comp (r : Relation A B) (s : Relation B C)
    (p : Requirement C) (x : A) :
    ((r.thenVia s).requires p).holds x ↔ (r.requires (s.requires p)).holds x := by
  constructor
  · rintro ⟨z, ⟨y, h, k⟩, t⟩
    exact ⟨y, h, z, k, t⟩
  · rintro ⟨y, h, z, k, t⟩
    exact ⟨z, ⟨y, h, k⟩, t⟩

end Gamelib
