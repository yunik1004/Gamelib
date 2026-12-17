import Gamelib.Verification.Reachability.Explore
import Gamelib.Physics.Frame
import Gamelib.Physics.Sweep.Basic
import Std.Data.HashMap

namespace Gamelib.Motion

structure SpatialIndex (I : Type) where
  size : Nat
  positive : size > 0
  buckets : Std.HashMap Point (List (I × Body))

private def axisCells (size : Nat) (center : Int) (half : Nat) :=
  let lo := (center - half) / size
  let hi := (center + half - 1) / size
  (List.range (hi-lo+1).toNat).map fun (i : Nat) => lo+i

private def cells (size : Nat) (b : Body) :=
  if !b.box.hasArea then [] else
    (axisCells size b.center.1 b.box.halfX).flatMap fun x =>
      (axisCells size b.center.2 b.box.halfY).map fun y => (x,y)

namespace SpatialIndex
variable {I : Type}

def build (size : Nat) (objects : List (I × Body)) (positive : size > 0 := by decide) :
    SpatialIndex I := Id.run do
  let mut buckets : Std.HashMap Point (List (I × Body)) := ∅
  for obj in objects do
    for cell in cells size obj.2 do
      buckets := buckets.insert cell (obj :: buckets.getD cell [])
  return ⟨size,positive,buckets⟩

def query [DecidableEq I] (index : SpatialIndex I) (area : Body) :=
  ((cells index.size area).flatMap fun cell =>
    (index.buckets.getD cell []).filterMap fun (i,b) =>
      if overlaps b.box b.center area.box area.center then some i else none).eraseDups

/-- Cover both endpoints and the full path between them. -/
private def envelope (b : Body) (d : Point) : Body :=
  ⟨⟨b.box.halfX + d.1.natAbs, b.box.halfY + d.2.natAbs⟩, b.center⟩

def blocked (index : SpatialIndex I) (b : Body) (delta : Point) : Bool :=
  (cells index.size (envelope b delta)).any fun cell =>
    (index.buckets.getD cell []).any fun (_,wall) =>
      (b.sweep delta wall (0,0)).isSome

/-- Explore translations against static obstacles. Reject invalid starting placements. -/
def region (index : SpatialIndex I) (start : Body) (moves : List Point) (limit : Nat) :
    Option (Reachability Point Point) := do
  guard (start.box.hasArea && !index.blocked start (0,0))
  let movement : Gamelib.System Point Point Unit := ⟨start.center, fun p d =>
    if index.blocked ⟨start.box,p⟩ d then none else some ⟨(p.1+d.1,p.2+d.2),[]⟩⟩
  return movement.explore moves limit
end SpatialIndex
end Gamelib.Motion
