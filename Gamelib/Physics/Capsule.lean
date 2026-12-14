import Gamelib.Space.Space3

namespace Gamelib.Motion

/-- Centerline endpoints may coincide. Coordinates and radius share one fixed-point unit. -/
structure Capsule where
  start : Vec3
  finish : Vec3
  radius : Nat
  deriving Repr, DecidableEq

namespace Capsule

private structure V where
  x : Rat
  y : Rat
  z : Rat

private def vector (p : Vec3) : V := ⟨p.x,p.y,p.z⟩
private def V.plus (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
private def V.scale (a : V) (t : Rat) : V := ⟨a.x*t,a.y*t,a.z*t⟩
private def V.dot (a b : V) := a.x*b.x + a.y*b.y + a.z*b.z
private def V.sq (a : V) := a.dot a
private def V.reject (a axis : V) := a.plus (axis.scale (-(a.dot axis)/axis.sq))

private def evaluate (p : V) (axes : List V) (params : List Rat) : V :=
  (axes.zip params).foldl (fun v (axis,t) => v.plus (axis.scale t)) p

private structure Minimum where
  distanceSq : Rat
  params : List Rat

/-- Minimize squared distance on a box of parameters. Check both faces and the
stationary point along the free axis. Parallel directions need only the faces. -/
private def minimize (p : V) (axes : List V) : Minimum :=
  match axes with
  | [] => ⟨p.sq,[]⟩
  | axis::tail => Id.run do
    let lo := minimize p tail
    let hi := minimize (p.plus axis) tail
    let best : Minimum := if lo.distanceSq ≤ hi.distanceSq then
      ⟨lo.distanceSq,0::lo.params⟩ else ⟨hi.distanceSq,1::hi.params⟩
    if axis.sq == 0 then return best
    let free := minimize (p.reject axis) (tail.map (·.reject axis))
    let t := -((evaluate p tail free.params).dot axis) / axis.sq
    if 0 ≤ t && t ≤ 1 && free.distanceSq < best.distanceSq then
      return ⟨free.distanceSq,t::free.params⟩
    return best
termination_by axes.length
decreasing_by all_goals simp

private def axes (a b : Capsule) :=
  [vector (a.finish - a.start),vector (b.start - b.finish)]

private def gap (a b : Capsule) (offset : V) :=
  let p := (vector (a.start - b.start)).plus offset
  let directions := axes a b
  evaluate p directions (minimize p directions).params

private def limit (a b : Capsule) : Rat := ((a.radius + b.radius : Nat) : Rat)^2

/-- Closed contact includes tangency. -/
def touches (a b : Capsule) : Bool :=
  (gap a b ⟨0,0,0⟩).sq ≤ limit a b

/-- An unnormalized direction from b to a at the closest points on the axes. -/
def normal (a b : Capsule) : Option (Rat × Rat × Rat) :=
  let v := gap a b ⟨0,0,0⟩
  if v.sq == 0 then none else some (v.x,v.y,v.z)

/-- Normal points from b to a. Intersecting centerlines have no unique direction. -/
def inward (a b : Capsule) (relative : Vec3) : Bool :=
  (gap a b ⟨0,0,0⟩).dot (vector relative) < 0

/-- Test the entire relative translation exactly, then bracket first contact
by bisection. The two orientations remain fixed during the step. -/
def sweep (a : Capsule) (da : Vec3) (b : Capsule) (db : Vec3) (bits : Nat := 16) :
    Option (Rat × Rat) := Id.run do
  if a.touches b then return some (0,0)
  let d := vector (da - db)
  let closest := minimize (vector (a.start - b.start)) (d :: axes a b)
  if closest.distanceSq > limit a b then return none
  let mut lo : Rat := 0
  let mut hi := closest.params.headD 1
  for _ in [:bits] do
    let mid := (lo+hi)/2
    if (gap a b (d.scale mid)).sq ≤ limit a b then hi := mid else lo := mid
  return some (lo,hi)

/-- Exclude tangential contacts. At an existing contact use the initial direction.
An exact endpoint contact uses the direction at the end of the step. -/
def enters (a : Capsule) (da : Vec3) (b : Capsule) (db : Vec3) : Bool :=
  let relative := da - db
  if a.touches b then a.inward b relative else
    let d := vector relative
    let closest := minimize (vector (a.start - b.start)) (d :: axes a b)
    let final := gap a b d
    closest.distanceSq < limit a b || (final.sq == limit a b && final.dot d < 0)

theorem sweep_initial (a b : Capsule) (da db : Vec3) (bits : Nat) (h : a.touches b) :
    a.sweep da b db bits = some (0,0) := by simp [sweep,h]

end Capsule
end Gamelib.Motion
