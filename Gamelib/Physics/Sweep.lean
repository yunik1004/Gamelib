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

private theorem positive_slab (d v t e : Rat) (hv : 0 < v) (he : 0 ≤ e) :
    (min ((-e-d)/v) ((e-d)/v) < t ∧ t < max ((-e-d)/v) ((e-d)/v)) ↔
    -e < d + t*v ∧ d + t*v < e := by
  have lower (x y : Rat) : min x y < t ↔ x < t ∨ y < t := by grind
  have upper (x y : Rat) : t < max x y ↔ t < x ∨ t < y := by grind
  simp only [lower,upper,Rat.div_lt_iff hv,Rat.lt_div_iff hv]
  grind

private def within (interval : Option (Rat × Rat)) (t : Rat) : Prop :=
  ∃ bounds, interval = some bounds ∧ bounds.1 < t ∧ t < bounds.2

/-- Strict overlap along one axis at time t for signed relative distance and speed. -/
def axisOverlap (d v : Int) (e : Nat) (t : Rat) : Prop :=
  -(e : Rat) < d + t * v ∧ (d : Rat) + t * v < e

private theorem slab_iff (d v : Int) (e : Nat) {t : Rat} (lo : 0 < t) (hi : t < 1) :
    within (slab d v e) t ↔ axisOverlap d v e t := by
  by_cases zero : v = 0
  · subst v
    have cast : (-(e : Rat) < d ∧ (d : Rat) < e) ↔ d.natAbs < e := by
      rw [← Rat.intCast_natCast,← Rat.intCast_neg,Rat.intCast_lt_intCast,Rat.intCast_lt_intCast]
      omega
    simp [slab,within,axisOverlap,Rat.add_zero,cast] <;> grind
  · have he : 0 ≤ (e : Rat) := Rat.natCast_nonneg
    simp [within,slab,zero,axisOverlap]
    by_cases pos : 0 < v
    · exact positive_slab _ _ _ _ (Rat.intCast_pos.mpr pos) he
    · have neg : 0 < -(v : Rat) := by rw [← Rat.intCast_neg,Rat.intCast_pos]; omega
      have eq (x y : Rat) : -x / -y = x / y := by grind
      have flip := positive_slab (-(d : Rat)) _ t _ neg he
      rw [show -(e : Rat) - -d = -((e : Rat)-d) by grind,
          show (e : Rat) - -d = -(-(e : Rat)-d) by grind,eq,eq,Rat.mul_neg] at flip
      rw [show min ((-(e : Rat)-d)/v) (((e : Rat)-d)/v) =
           min (((e : Rat)-d)/v) ((-(e : Rat)-d)/v) by grind,
          show max ((-(e : Rat)-d)/v) (((e : Rat)-d)/v) =
           max (((e : Rat)-d)/v) ((-(e : Rat)-d)/v) by grind,flip]
      grind

/-- Positive-area overlap after a fraction t of the two linear displacements. -/
def Body.overlapAt (a : Body) (da : Point) (b : Body) (db : Point) (t : Rat) : Prop :=
  a.box.hasArea ∧ b.box.hasArea ∧
  axisOverlap (a.center.1-b.center.1) (da.1-db.1) (a.box.halfX+b.box.halfX) t ∧
  axisOverlap (a.center.2-b.center.2) (da.2-db.2) (a.box.halfY+b.box.halfY) t

theorem Body.sweep_interior (a : Body) (da : Point) (b : Body) (db : Point)
    {t : Rat} (lo : 0 < t) (hi : t < 1) :
    (∃ bounds, a.sweep da b db = some bounds ∧ bounds.1 < t ∧ t < bounds.2) ↔
      a.overlapAt da b db t := by
  unfold overlapAt
  rw [← slab_iff _ _ _ lo hi,← slab_iff _ _ _ lo hi]
  cases x : slab (a.center.1-b.center.1) (da.1-db.1) (a.box.halfX+b.box.halfX) <;>
    cases y : slab (a.center.2-b.center.2) (da.2-db.2) (a.box.halfY+b.box.halfY) <;>
    simp only [sweep,x,y,within,guard] <;> split <;> simp [failure] <;> grind

theorem Body.sweep_bounds {a b : Body} {da db : Point} {bounds : Rat × Rat}
    (h : a.sweep da b db = some bounds) :
    0 ≤ bounds.1 ∧ bounds.1 < bounds.2 ∧ bounds.2 ≤ 1 := by
  cases x : slab (a.center.1-b.center.1) (da.1-db.1) (a.box.halfX+b.box.halfX) <;>
    cases y : slab (a.center.2-b.center.2) (da.2-db.2) (a.box.halfY+b.box.halfY) <;>
    simp only [sweep,x,y,guard] at h <;> split at h <;> simp [failure] at h <;> grind

theorem Body.sweep_iff (a : Body) (da : Point) (b : Body) (db : Point) :
    (a.sweep da b db).isSome ↔ ∃ t : Rat, 0 < t ∧ t < 1 ∧ a.overlapAt da b db t := by
  constructor
  · intro h
    obtain ⟨bounds,hit⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨first,gap,last⟩ := sweep_bounds hit
    let t := (bounds.1 + bounds.2) / 2
    have mid : bounds.1 < t ∧ t < bounds.2 := by
      simp only [t,Rat.lt_div_iff (by decide : (0 : Rat) < 2),
        Rat.div_lt_iff (by decide : (0 : Rat) < 2)]
      grind
    have lo : 0 < t := by grind
    have hi : t < 1 := by grind
    exact ⟨t,lo,hi,(a.sweep_interior da b db lo hi).mp ⟨bounds,hit,mid⟩⟩
  · rintro ⟨t,lo,hi,overlap⟩
    obtain ⟨_,hit,_⟩ := (a.sweep_interior da b db lo hi).mpr overlap
    exact Option.isSome_iff_exists.mpr ⟨_,hit⟩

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
