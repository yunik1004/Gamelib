import Gamelib.Core.Checked
import Gamelib.Core.Probability
import Gamelib.Presentation.Feedback

namespace Gamelib

/-- The channel and catalog are part of the type accepted by a slot. -/
structure SlotRef {I C : Type} [DecidableEq I] [DecidableEq C]
    (catalog : Catalog I C) (channel : C) where
  id : I
  valid : catalog.issue id channel = none := by decide

/-- Inherited edits run before the local override. -/
structure Template (P A : Type) where
  build : P → A

namespace Template
variable {P Q A : Type}

def derive (base : Template P A) (edit : P → A → A) : Template P A :=
  ⟨fun p => edit p (base.build p)⟩

def adapt (base : Template P A) (params : Q → P) : Template Q A :=
  ⟨base.build ∘ params⟩

def generate (base : Template P A) (params : Distribution P) :=
  params.map base.build

/-- Supply the random words explicitly so generation is reproducible. -/
def sample (base : Template P A) (params : Distribution P) (words : List Nat) :=
  words.map fun w => base.build (params.draw ⟨w % _,Nat.mod_lt _ params.positive⟩)

def checked (base : Template P A) (rule : Check A) (p : P) :=
  rule.validate (base.build p)

theorem derive_build (base : Template P A) (edit : P → A → A) (p : P) :
    (base.derive edit).build p = edit p (base.build p) := rfl

end Template
end Gamelib
