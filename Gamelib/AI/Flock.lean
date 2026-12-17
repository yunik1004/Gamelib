import Gamelib.Space.Space3

/-! Synchronous flock movement in fixed-point coordinates. -/

namespace Gamelib

/-- Neighborhood radii, integer steering gains and a per-axis speed cap. -/
structure Flock where
  radius : Nat
  personalSpace : Nat
  cohesion : Nat
  alignment : Nat
  separation : Nat
  maxSpeed : Nat
  deriving Repr

namespace Flock

structure Member where
  position : Vec3
  velocity : Vec3
  deriving DecidableEq, Repr

private def mean (xs : List Member) (offset : Member → Vec3) (gain : Nat) : Vec3 :=
  let sum := xs.foldl (fun acc x => acc + offset x) (⟨0,0,0⟩ : Vec3)
  let scale := fun v : Int => (v * gain).tdiv xs.length
  ⟨scale sum.x, scale sum.y, scale sum.z⟩

private def limit (cap : Nat) (v : Int) := max (-(cap : Int)) (min v (cap : Int))

private theorem limit_bounds (cap : Nat) (v : Int) :
    -(cap : Int) ≤ limit cap v ∧ limit cap v ≤ cap := by
  unfold limit
  omega

/-- Supply other members only. Add the weighted mean position and velocity
differences, then repel neighbors inside personal space by their mean offset.
Each term truncates toward zero and empty groups contribute zero. -/
def steer (f : Flock) (self : Member) (others : List Member) : Vec3 :=
  let near := others.filter fun x => self.position.within x.position f.radius
  let close := near.filter fun x => self.position.within x.position f.personalSpace
  let v := self.velocity + mean near (·.position - self.position) f.cohesion +
    mean near (·.velocity - self.velocity) f.alignment +
    mean close (self.position - ·.position) f.separation
  ⟨limit f.maxSpeed v.x,limit f.maxSpeed v.y,limit f.maxSpeed v.z⟩

theorem steer_bounds (f : Flock) (self : Member) (others : List Member) :
    let v := f.steer self others
    let cap : Int := f.maxSpeed
    (-cap ≤ v.x ∧ v.x ≤ cap) ∧ (-cap ≤ v.y ∧ v.y ≤ cap) ∧ (-cap ≤ v.z ∧ v.z ≤ cap) :=
  ⟨limit_bounds ..,limit_bounds ..,limit_bounds ..⟩

/-- Advance every member from the same snapshot. Supply each ID once.
The visibility predicate can restrict which neighbors influence each member. -/
def step {I : Type} [DecidableEq I] (f : Flock) (ids : List I) (snapshot : I → Member)
    (visible : I → I → Bool := fun _ _ => true) : List (I × Member) :=
  ids.map fun i =>
    let others := ids.filter fun j => j != i && visible i j
    let self := snapshot i
    let v := f.steer self (others.map snapshot)
    (i,⟨self.position + v,v⟩)

theorem step_ids {I : Type} [DecidableEq I] (f : Flock) (ids : List I)
    (snapshot : I → Member) (visible : I → I → Bool) :
    (f.step ids snapshot visible).map Prod.fst = ids := by simp [step,Function.comp_def]

end Flock
end Gamelib
