import Gamelib.Core.Structure
import Gamelib.Time.Spacetime
namespace Gamelib

structure Asset (Id Content : Type) where
  id : Id
  intent : String
  content : Content
  deriving DecidableEq, Repr

structure RGB where
  red : UInt8
  green : UInt8
  blue : UInt8
  deriving DecidableEq, Repr

structure Visual (Geometry Material Color : Type) where
  geometry : Geometry
  material : Material
  color : Color
  deriving DecidableEq, Repr

/-- Typed requirements on a visual asset. Colors can be exact or drawn
from a project-defined palette. -/
inductive VisualRule (I G M C : Type) where
  | id (expected : I)
  | geometry (expected : G)
  | material (expected : M)
  | color (expected : C)
  | palette (colors : List C)
  deriving Repr, DecidableEq

def VisualRule.accepts {I G M C : Type} [DecidableEq I] [DecidableEq G]
    [DecidableEq M] [DecidableEq C] (rule : VisualRule I G M C)
    (a : Asset I (Visual G M C)) : Bool :=
  match rule with
  | .id i => a.id == i
  | .geometry g => a.content.geometry == g
  | .material m => a.content.material == m
  | .color c => a.content.color == c
  | .palette colors => colors.contains a.content.color

inductive VisualField where
  | id | geometry | material | color
  deriving Repr, DecidableEq

inductive VisualRelation where
  | same (field : VisualField)
  | different (field : VisualField)
  deriving Repr, DecidableEq

def VisualField.matches {I G M C : Type} [DecidableEq I] [DecidableEq G]
    [DecidableEq M] [DecidableEq C] (field : VisualField)
    (a b : Asset I (Visual G M C)) : Bool :=
  match field with
  | .id => a.id == b.id
  | .geometry => a.content.geometry == b.content.geometry
  | .material => a.content.material == b.content.material
  | .color => a.content.color == b.content.color

def VisualRelation.accepts {I G M C : Type} [DecidableEq I] [DecidableEq G]
    [DecidableEq M] [DecidableEq C] (rule : VisualRelation)
    (a b : Asset I (Visual G M C)) : Bool :=
  match rule with
  | .same field => field.matches a b
  | .different field => !field.matches a b

structure Audio (Clip Bus Gain : Type) where
  clip : Clip
  bus : Bus
  gain : Gain
  deriving Repr, DecidableEq

structure Animation (Time Pose : Type) where
  frames : Timeline Time Pose
  deriving Repr

structure Camera (World View : Type) where
  projection : Transform World View
  visible : Region World

structure Layout (Widget Point : Type) where
  elements : List Widget
  bounds : Widget → Region Point

def Layout.contained {W P : Type} (l : Layout W P) (viewport : Region P) : Prop :=
  ∀ w ∈ l.elements, ∀ p, l.bounds w p → viewport p

end Gamelib

namespace Gamelib.Asset

/-- Derive a new identity while preserving the base payload except for explicit edits. -/
def variant {I D : Type} (base : Asset I D) (id : I) (edit : D → D) : Asset I D :=
  { base with id, content := edit base.content }

end Gamelib.Asset
