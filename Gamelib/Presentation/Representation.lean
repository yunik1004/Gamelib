import Gamelib.Core.Structure
import Gamelib.Time.Spacetime
namespace Gamelib

structure Asset (Id Content : Type) where
  id : Id
  intent : String
  content : Content
  deriving Repr

structure RGB where
  red : UInt8
  green : UInt8
  blue : UInt8
  deriving DecidableEq, Repr

structure Visual (Geometry Material Color : Type) where
  geometry : Geometry
  material : Material
  color : Color
  deriving Repr

structure Audio (Clip Bus Gain : Type) where
  clip : Clip
  bus : Bus
  gain : Gain
  deriving Repr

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
