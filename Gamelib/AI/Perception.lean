import Gamelib.Space.Rigid

/-! Directional vision with segment occlusion and shared observations. -/

namespace Gamelib

/-- A circular cone with inclusive range and half-angle up to 90 degrees.
Use the squared cosine of the half-angle, e.g. 1/2 for 45 degrees. -/
structure Sight where
  eye : Vec3
  forward : Vec3
  radius : Nat
  cosSq : Rat
  deriving Repr

namespace Sight

private def dot (a b : Vec3) := a.x*b.x + a.y*b.y + a.z*b.z

/-- Reject a zero direction or invalid cosine. The eye itself lies in every valid cone. -/
def inCone (s : Sight) (p : Vec3) : Bool :=
  let v := p - s.eye
  let d := dot s.forward v
  let norm := dot s.forward s.forward
  0 < norm && 0 ≤ s.cosSq && s.cosSq ≤ 1 && s.eye.within p s.radius &&
    0 ≤ d && s.cosSq * (norm * dot v v : Int) ≤ ((d*d : Int) : Rat)

/-- Every supplied box is opaque, including its boundary. -/
def sees (s : Sight) (walls : List Box3) (p : Vec3) :=
  s.inCone p && !(walls.any fun wall => (wall.clipSegment s.eye.toVector p.toVector).isSome)

theorem sees_iff (s : Sight) (walls : List Box3) (p : Vec3) :
    s.sees walls p ↔ s.inCone p ∧ ∀ wall ∈ walls, wall.clipSegment s.eye.toVector p.toVector = none := by
  simp [sees]

/-- An in-cone target is hidden exactly when some point of the closed
eye-to-target segment belongs to a supplied wall. -/
theorem hidden_iff (s : Sight) (walls : List Box3) (p : Vec3) (inside : s.inCone p) :
    s.sees walls p = false ↔ ∃ wall ∈ walls, ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
      wall.ContainsPoint (s.eye.toVector.lerp p.toVector t) := by
  simp only [sees,inside,Bool.true_and,Bool.not_eq_false',List.any_eq_true,
    Box3.clipSegment_isSome]

/-- Members share line of sight. Keep target order and count each occurrence
once, even when several observers see it. -/
def shared {A : Type} (observers : List Sight) (walls : List Box3)
    (position : A → Vec3) (targets : List A) : List A :=
  targets.filter fun a => observers.any fun s => s.sees walls (position a)

theorem mem_shared {A : Type} {observers : List Sight} {walls : List Box3}
    {position : A → Vec3} {targets : List A} {a : A} :
    a ∈ shared observers walls position targets ↔
      a ∈ targets ∧ ∃ s ∈ observers, s.sees walls (position a) := by
  simp [shared]

end Sight
end Gamelib
