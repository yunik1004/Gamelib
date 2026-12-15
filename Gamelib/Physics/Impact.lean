import Gamelib.Physics.Trajectory

namespace Gamelib.Motion

/-- Fraction of incoming normal speed retained after a frictionless impact. -/
structure Restitution where
  value : Rat
  valid : 0 ≤ value ∧ value ≤ 1

namespace Restitution

def slide : Restitution := ⟨0,by grind⟩
def elastic : Restitution := ⟨1,by grind⟩

def of? (value : Rat) : Option Restitution :=
  if h : 0 ≤ value ∧ value ≤ 1 then some ⟨value,h⟩ else none

theorem of_isSome (value : Rat) : (of? value).isSome ↔ 0 ≤ value ∧ value ≤ 1 := by
  unfold of?
  split <;> simp_all

end Restitution

/-- State at the entry boundary of a sweep. The obstacle keeps its velocity. -/
structure Impact where
  time : Rat
  separation : Rat × Rat
  extent : Nat × Nat
  relative : Rat × Rat
  obstacle : Rat × Rat
  deriving Repr, DecidableEq

namespace Impact

/-- Build the impact from the same relative path used for the overlap check. -/
def sweep (a b : Box) (d v obstacle : Rat × Rat) (first last : Rat) : Option Impact := do
  let (t,_) ← a.sweepRelative b d v first last
  return ⟨t,(d.1+t*v.1,d.2+t*v.2),(a.halfX+b.halfX,a.halfY+b.halfY),v,obstacle⟩

def inside (d : Rat) (extent : Nat) : Bool := -(extent : Rat) < d && d < extent

/-- Reflect only an inward component on a separating axis. -/
def component (e : Restitution) (d : Rat) (extent : Nat) (v : Rat) : Rat :=
  if (d ≤ -(extent : Rat) ∧ 0 < v) ∨ ((extent : Rat) ≤ d ∧ v < 0) then
    -e.value * v
  else v

variable (hit : Impact) (e : Restitution)

def penetrating : Bool :=
  inside hit.separation.1 hit.extent.1 && inside hit.separation.2 hit.extent.2

/-- World velocity after impact. An existing penetration needs position correction. -/
def outgoing? : Option (Rat × Rat) :=
  if hit.penetrating then none else
    some (hit.obstacle.1 + component e hit.separation.1 hit.extent.1 hit.relative.1,
          hit.obstacle.2 + component e hit.separation.2 hit.extent.2 hit.relative.2)

theorem outgoing_none : hit.outgoing? e = none ↔ hit.penetrating := by
  simp [outgoing?]

theorem tangent {d v : Rat} {extent : Nat} (h : inside d extent) :
    component e d extent v = v := by
  simp [inside] at h
  unfold component
  split <;> grind

theorem component_bound (d : Rat) (extent : Nat) (v : Rat) :
    min v (-v) ≤ component e d extent v ∧ component e d extent v ≤ max v (-v) := by
  obtain ⟨lo,hi⟩ := e.valid
  unfold component
  split
  · by_cases h : 0 ≤ v
    · have := Rat.mul_le_mul_of_nonneg_right lo h
      have := Rat.mul_le_mul_of_nonneg_right hi h
      grind
    · have neg : 0 ≤ -v := by grind
      have := Rat.mul_le_mul_of_nonneg_right lo neg
      have := Rat.mul_le_mul_of_nonneg_right hi neg
      grind
  · grind

private theorem stays_out {d v t : Rat} {extent : Nat}
    (outside : ¬ inside d extent) (later : 0 ≤ t) :
    ¬ inside (d + t * component e d extent v) extent := by
  have lo := e.valid.1
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at *
  by_cases zero : extent = 0
  · subst extent; simp; grind
  have positive : 0 < (extent : Rat) := Rat.natCast_pos.mpr (by omega)
  by_cases left : d ≤ -(extent : Rat)
  · have sign : component e d extent v ≤ 0 := by
      unfold component
      split
      · have pos : 0 ≤ v := by grind
        have := Rat.mul_le_mul_of_nonneg_right lo pos
        grind
      · grind
    have := Rat.mul_le_mul_of_nonneg_left sign later
    grind
  · have sign : 0 ≤ component e d extent v := by
      unfold component
      split
      · have neg : 0 ≤ -v := by grind
        have := Rat.mul_le_mul_of_nonneg_right lo neg
        grind
      · grind
    have := Rat.mul_le_mul_of_nonneg_left sign later
    grind

/-- While both boxes keep their post-impact velocities, their interiors stay disjoint. -/
theorem no_reentry {out : Rat × Rat} (h : hit.outgoing? e = some out)
    (t : Rat) (later : 0 ≤ t) :
    ¬ (inside (hit.separation.1 + t * (out.1 - hit.obstacle.1)) hit.extent.1 ∧
       inside (hit.separation.2 + t * (out.2 - hit.obstacle.2)) hit.extent.2) := by
  unfold outgoing? at h
  split at h
  · contradiction
  rename_i ok
  simp only [penetrating,Bool.and_eq_true] at ok
  obtain rfl := Option.some.inj h
  have sub (a b : Rat) : a+b-a = b := by grind
  simp only [sub]
  rintro ⟨x,y⟩
  by_cases hx : inside hit.separation.1 hit.extent.1
  · exact stays_out e (fun hy => ok ⟨hx,hy⟩) later y
  · exact stays_out e hx later x

end Impact

/-- First impact within the next tick for two boxes with constant velocities. -/
def Body.impact? (a : Body) (da : Point) (b : Body) (db : Point) : Option Impact :=
  Impact.sweep a.box b.box
    (((a.center.1-b.center.1 : Int) : Rat), ((a.center.2-b.center.2 : Int) : Rat))
    (((da.1-db.1 : Int) : Rat), ((da.2-db.2 : Int) : Rat))
    ((db.1 : Rat),(db.2 : Rat)) 0 1

theorem Body.impact_time (a : Body) (da : Point) (b : Body) (db : Point) :
    (a.impact? da b db).map Impact.time = (a.sweep da b db).map Prod.fst := by
  unfold impact? Impact.sweep Body.sweep
  cases Box.sweepRelative .. <;> simp

/-- Impact between two paths during step n, with time measured from tick n. -/
def Trajectory.impact? (a b : Trajectory) (n : Nat) :=
  (a.body n).impact? (a.delta n) (b.body n) (b.delta n)

theorem Trajectory.blocker_impact {Id : Type} (a : Trajectory) (scene : List (Id × Trajectory))
    {ticks : Nat} {id : Id} {time : Rat} (h : (id,time) ∈ a.blockers scene ticks) :
    ∃ n < ticks, ∃ b, (id,b) ∈ scene ∧ ∃ hit, a.impact? b n = some hit ∧
      (n : Rat) + hit.time = time := by
  obtain ⟨n,lt,b,mem,bounds,sweep,eq⟩ := a.blocker_source scene h
  have same := (a.body n).impact_time (a.delta n) (b.body n) (b.delta n)
  rw [sweep] at same
  change (a.impact? b n).map Impact.time = _ at same
  cases e : a.impact? b n <;> simp [e] at same
  exact ⟨n,lt,b,mem,_,e,by rwa [same]⟩

end Gamelib.Motion
