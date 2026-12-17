import Gamelib.Space.UnitDirection

namespace GamelibTest.UnitDirection
open Gamelib

#guard (UnitDirection.ofVector ⟨0,0,0⟩).isNone
#guard (UnitDirection.ofVector ⟨0,0,-1/1000⟩).isSome

private def east : UnitDirection := {axis := ⟨1,0,0⟩}
private def north : UnitDirection := {axis := ⟨0,1,0⟩}
private def diagonal : UnitDirection := {axis := ⟨1,-1,0⟩}
private def scaled : UnitDirection := {axis := ⟨3/7,-3/7,0⟩}
private def opposite : UnitDirection := {axis := ⟨-2,2,0⟩}

#guard diagonal.components.1.toRat? == none
#guard diagonal.components.2.2.toRat? == some 0
#guard diagonal.components.2.1.square == 1/2
#guard (diagonal.cosine scaled).toRat? == some 1
#guard (diagonal.cosine opposite).toRat? == some (-1)
#guard (east.cosine north).atLeast 0
#guard !(east.cosine north).atLeast (1/1000)

-- Distinguish the two sides of a cone without rounding the diagonal.
#guard (diagonal.cosine east).atLeast (7/10)
#guard !(diagonal.cosine east).atLeast (71/100)
#guard !(diagonal.cosine north).atLeast (-7/10)
#guard (diagonal.cosine north).atLeast (-71/100)
#guard (diagonal.cosine east).bounds? 10 == some (7/10,3/4)
#guard (diagonal.cosine north).bounds? 10 == some (-3/4,-7/10)
#guard (diagonal.cosine north).bounds? 0 == none

private def quarter : Rotation3 := {q := ⟨2,0,0,2⟩}
#guard east.rotate quarter == north
#guard (diagonal.rotate quarter).rotate quarter.inverse == diagonal
#guard ((diagonal.rotate quarter).cosine (east.rotate quarter)) == diagonal.cosine east

-- A 3-4-5 axis has rational components despite the fractional original scale.
private def triangle : UnitDirection := {axis := ⟨-3/7,4/7,0⟩}
#guard triangle.components.1.toRat? == some (-3/5)
#guard triangle.components.1.bounds? 1 == some (-3/5,-3/5)
#guard (triangle.cosine east).atLeast (-3/5)
#guard !(triangle.cosine east).atLeast (-1/2)

private def samples : List Rat := (List.range 21).map fun (i : Nat) => ((i : Rat)-10)/3

-- Compare signed thresholds against explicit division at five rational lengths.
#guard [1/5,1/2,1,3,10].all fun (length : Rat) =>
  if h : 0 < length then samples.all fun n =>
    let ratio : RootRatio := ⟨n,length*length,Rat.mul_pos h h⟩
    ratio.toRat? == some (n / length) &&
      samples.all fun t => ratio.atLeast t == decide (t ≤ n / length)
  else false

end GamelibTest.UnitDirection
