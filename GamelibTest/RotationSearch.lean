import Gamelib.Physics.RotationSearch

namespace GamelibTest.RotationSearch
open Gamelib Gamelib.Motion

private def swing : RigidSweep := ⟨{},{rotation := {q := ⟨0,0,0,1⟩}}⟩
private def point (x y : Rat) : Sphere Unit := {id := (),center := ⟨x,y,0⟩,radius := 0}
private def check (b : Sphere Unit) := RotationSearch.search swing ⟨{},{}⟩ (point 2 0) b
#guard check (point 2 0) 0 == .hit 0
#guard check (point (-2) 0) 0 == .hit 1
#guard check (point 0 2) 0 == .hit (1/2)
#guard check (point (8/5) (6/5)) 0 == .unresolved 0 1
#guard check (point (8/5) (6/5)) 1 == .hit (1/4)
#guard check (point 0 3) 4 == .clear
#guard (match check (point (6/5) (8/5)) 7 with
  | .unresolved l h => l ≤ 1/3 && h - l == 1/128
  | _ => false)

private def compare (x y : Nat) : Bool :=
  let a := point 2 0
  let b := {point ((x : Rat)-3) ((y : Rat)-3) with radius := 1/2, nonneg := by decide +kernel}
  let atTick := fun t => a.touches b (swing.atTime t) {}
  match RotationSearch.search swing ⟨{},{}⟩ a b 3 with
  | .clear => (List.range 33).all fun i => !(atTick (i/32 : Rat))
  | .hit t => atTick t
  | .unresolved l _ => (List.range 33).all fun i => l ≤ (i/32 : Rat) || !(atTick (i/32 : Rat))
#guard (List.range 7).all fun x => (List.range 7).all (compare x)

end GamelibTest.RotationSearch
