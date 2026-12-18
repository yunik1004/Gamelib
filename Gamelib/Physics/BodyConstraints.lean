import Gamelib.Space.Rigid

/-! Inspect moving compounds and links at rational fractions of a frame. -/

namespace Gamelib.Motion

/-- A translation and a sign-aligned quaternion arc between two poses. -/
structure RigidSweep where
  start : Rigid3
  stop : Rigid3
  deriving Repr, DecidableEq

/-- Sample translation and rotation at the same fraction. Clamp to the
endpoints outside the frame. Angular speed need not be constant. -/
def RigidSweep.atTime (s : RigidSweep) (t : Rat) : Rigid3 :=
  if t ≤ 0 then s.start else if 1 ≤ t then s.stop else
    ⟨s.start.position.lerp s.stop.position t,s.start.rotation.mix s.stop.rotation t⟩

theorem RigidSweep.distance (s : RigidSweep) (t : Rat) (a b : Vector3) :
    ((s.atTime t).point a - (s.atTime t).point b).normSq = (a-b).normSq :=
  Rigid3.distance _ _ _

/-- A local collision sphere with a caller-supplied part identifier. -/
structure Sphere (I : Type) where
  id : I
  center : Vector3
  radius : Rat
  nonneg : 0 ≤ radius := by decide +kernel
  deriving Repr

variable {I J : Type}

def Sphere.touches (a : Sphere I) (b : Sphere J) (left right : Rigid3) : Bool :=
  (left.point a.center - right.point b.center).normSq ≤
    (a.radius+b.radius)*(a.radius+b.radius)

/-- List all touching pairs at this instant in left-major input order.
This query does not search for earlier contacts between samples. -/
def contactsAt (left right : RigidSweep) (as : List (Sphere I)) (bs : List (Sphere J))
    (t : Rat) : List (I × J) :=
  let a := left.atTime t
  let b := right.atTime t
  as.flatMap fun x => bs.filterMap fun y => if x.touches y a b then some (x.id,y.id) else none

theorem mem_contactsAt (left right : RigidSweep) (as : List (Sphere I)) (bs : List (Sphere J))
    (t : Rat) (i : I) (j : J) :
    (i,j) ∈ contactsAt left right as bs t ↔
      ∃ x ∈ as, ∃ y ∈ bs, x.touches y (left.atTime t) (right.atTime t) ∧ x.id = i ∧ y.id = j := by
  simp [contactsAt,List.mem_flatMap,List.mem_filterMap]

/-- Restrict the squared distance between two body-local anchors.
A zero upper bound pins the anchors together. -/
structure Link (B : Type) where
  left : B
  fromPoint : Vector3
  right : B
  toPoint : Vector3
  distanceSq : Interval Rat

variable {B : Type}

def Link.accepts (l : Link B) (poses : B → Rigid3) : Bool :=
  l.distanceSq.contains
    ((poses l.left).point l.fromPoint - (poses l.right).point l.toPoint).normSq

/-- Evaluate all links against the same configuration. -/
def brokenLinks (links : List (Link B)) (poses : B → Rigid3) :=
  links.filter fun l => !l.accepts poses

theorem brokenLinks_eq_nil_iff (links : List (Link B)) (poses : B → Rigid3) :
    brokenLinks links poses = [] ↔ ∀ l ∈ links, l.accepts poses := by
  simp [brokenLinks,List.filter_eq_nil_iff]

end Gamelib.Motion
