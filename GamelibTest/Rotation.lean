import Gamelib.Space.Rotation
import Gamelib.Presentation.Animation

namespace GamelibTest.Rotation
open Gamelib

private def x : Vector3 := ⟨1,0,0⟩
private def y : Vector3 := ⟨0,1,0⟩
private def z : Vector3 := ⟨0,0,1⟩
private def yaw : Rotation3 := {q := ⟨1,0,1,0⟩}
private def pitch : Rotation3 := {q := ⟨1,1,0,0⟩}
private def turn : Rotation3 := {q := ⟨0,0,1,0⟩}
private def start := Rotation3.identity

#guard (Rotation3.ofQuaternion ⟨0,0,0,0⟩).isNone
#guard (Rotation3.ofUnit ⟨1,0,1,0⟩).isNone
#guard (Rotation3.ofUnit ⟨3/5,0,4/5,0⟩).isSome
#guard yaw.rotate z == x
#guard yaw.rotate y == y
#guard (yaw.compose pitch).rotate z == ⟨0,-1,0⟩
#guard (pitch.compose yaw).rotate z == x
#guard yaw.inverse.rotate x == z
#guard (start.mix turn (1/2)).rotate z == x
#guard (start.mix turn.opposite (1/2)).rotate z == x
#guard (yaw.mix yaw.opposite (1/2)).rotate z == x
#guard (start.mix turn (-1)).rotate z == z
#guard (start.mix turn 2).rotate z == ⟨0,0,-1⟩
#guard (Rotation3.mk ⟨2,0,1,0⟩ (by decide +kernel)).rotate z == ⟨4/5,0,3/5⟩

private def sample : Option (List Vector3) := do
  let anim : Animation Nat Rotation3 := ⟨[⟨0,start⟩,⟨4,turn.opposite⟩]⟩
  let clip ← anim.prepare 6
  return (List.finRange clip.duration).map fun t => (clip.sample Rotation3.mix t).rotate z

#guard sample == some [z,⟨3/5,0,4/5⟩,x,⟨3/5,0,-4/5⟩,⟨0,0,-1⟩,⟨0,0,-1⟩]

private def check (n : Nat) : Bool :=
  let values : List Rotation3 := [start,yaw,pitch,turn,{q := ⟨1,2,-3,4⟩},{q := ⟨1,-4,2,-3⟩}]
  let a := values[n%6]?.getD start
  let b := values[n/6%6]?.getD start
  let t := ((n/36 : Nat) : Rat)/10
  let r := a.mix b t
  [x,y,z,(Vec3.mk (-3) 5 7).toVector].all fun v =>
    let u := r.rotate v
    u.normSq == v.normSq && r.inverse.rotate u == v &&
      (a.opposite.mix b t).rotate v == u && (a.mix b.opposite t).rotate v == u &&
      (r.compose b).rotate v == r.rotate (b.rotate v)

#guard (List.range 396).all check

end GamelibTest.Rotation
