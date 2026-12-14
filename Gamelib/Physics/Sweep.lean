import Gamelib.Verification.Reachability
import Gamelib.Physics.Motion
import Std.Data.HashMap

namespace Gamelib.Motion

inductive Rotation where
  | identity | left | half | right
  deriving Repr, DecidableEq

def Rotation.apply (r : Rotation) (p : Point) : Point :=
  match r with
  | .identity => p
  | .left => (-p.2,p.1)
  | .half => (-p.1,-p.2)
  | .right => (p.2,-p.1)

def Rotation.inverse : Rotation → Rotation
  | .left => .right
  | .right => .left
  | r => r

structure Frame where
  origin : Point
  rotation : Rotation

def Frame.world (f : Frame) (p : Point) : Point :=
  let q := f.rotation.apply p
  (f.origin.1 + q.1, f.origin.2 + q.2)

def Frame.localPoint (f : Frame) (p : Point) :=
  f.rotation.inverse.apply (p.1 - f.origin.1,p.2 - f.origin.2)

theorem Frame.roundTrip (f : Frame) (p : Point) : f.localPoint (f.world p) = p := by
  cases f with
  | mk origin r => cases r <;> apply Prod.ext <;> simp [localPoint,world,Rotation.inverse,Rotation.apply] <;> omega

structure Body where
  box : Box
  center : Point

private def slab (dist speed : Int) (extent : Nat) : Option (Rat × Rat) :=
  if speed == 0 then
    if dist.natAbs < extent then some (0,1) else none
  else
    let lo := (-(extent : Rat) - dist) / speed
    let hi := ((extent : Rat) - dist) / speed
    some (min lo hi,max lo hi)

/-- Bounds of positive-area overlap during a linear step. Tangency alone has zero duration. -/
def Body.sweep (a : Body) (da : Point) (b : Body) (db : Point) : Option (Rat × Rat) := do
  guard (a.box.hasArea && b.box.hasArea)
  let (x0,x1) ← slab (a.center.1-b.center.1) (da.1-db.1) (a.box.halfX+b.box.halfX)
  let (y0,y1) ← slab (a.center.2-b.center.2) (da.2-db.2) (a.box.halfY+b.box.halfY)
  let enter := max 0 (max x0 y0)
  let leave := min 1 (min x1 y1)
  guard (enter < leave)
  return (enter,leave)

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
