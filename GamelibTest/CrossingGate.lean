import Gamelib.Space.Crossing.Gate

namespace GamelibTest.CrossingGate
open Gamelib

private abbrev Point := Rat × Rat

private def bar : Crossing.Gate Nat := ⟨7,(0,0),(2,0),3⟩

#guard bar.trigger? .reach (0,-1) (0,1) == some ⟨7,-2,2,3⟩
#guard bar.trigger? .reach (2,-1) (2,1) == some ⟨7,-2,2,3⟩
#guard (bar.trigger? .reach (-1/100,-1) (-1/100,1)).isNone
#guard (bar.trigger? .reach (201/100,-1) (201/100,1)).isNone
#guard (bar.trigger? .reach (1,1) (1,-1)).isNone
#guard (bar.trigger? .exceed (1,-1) (1,0)).isNone
#guard (bar.trigger? .exceed (1,0) (1,1)).isSome
#guard (bar.trigger? .reach (1,0) (1,0)).isNone
#guard (bar.trigger? .exceed (-1,0) (3,0)).isNone
#guard (({ bar with b := bar.a }).trigger? .reach (0,-1) (0,1)).isNone

private def diagonal : Crossing.Gate Nat := ⟨8,(0,0),(2,2),1⟩
#guard Crossing.reach.sweepGates (2,0) (-1,0) [diagonal] == [⟨2/3,8⟩]
#guard Crossing.reach.sweepGates (4,2) (1,5) [diagonal] == []
#guard Crossing.reach.sweepGates (0,3) (3,0)
    [{ diagonal with a := diagonal.b, b := diagonal.a }] == [⟨1/2,8⟩]

private def gates : List (Crossing.Gate Nat) :=
  [bar,diagonal,⟨9,(-1,-1),(1,-1),9⟩,bar,⟨10,(1,1),(2,1),0⟩]
#guard Crossing.reach.sweepGates (0,-2) (0,2) gates ==
  [⟨1/4,9⟩,⟨1/2,8⟩,⟨1/2,7⟩,⟨1/2,7⟩]
#guard Crossing.reach.sweepGates (0,-2) (0,2) gates (some (1/2)) == [⟨1/4,9⟩]

-- Solve start + t * motion = a + u * span for both segment parameters.
private def intersection (mode : Crossing) (a b start stop : Point) : Option Rat := do
  let dx := stop.1 - start.1
  let dy := stop.2 - start.2
  let gx := b.1 - a.1
  let gy := b.2 - a.2
  let det := gx * dy - gy * dx
  guard (0 < det)
  let x := a.1 - start.1
  let y := a.2 - start.2
  let u := (dx * y - dy * x) / det
  guard (0 ≤ u ∧ u ≤ 1)
  let t := (gx * y - gy * x) / det
  match mode with
  | .reach => guard (0 < t ∧ t ≤ 1)
  | .exceed => guard (0 ≤ t ∧ t < 1)
  return t

private def lattice : List Point :=
  let coords : List Rat := [-1,0,1]
  coords.flatMap fun x => coords.map fun y => (x,y)

#guard [Crossing.reach,Crossing.exceed].all fun mode =>
  lattice.all fun a => lattice.all fun b =>
    let gate : Crossing.Gate Nat := ⟨7,a,b,3⟩
    lattice.all fun start => lattice.all fun stop =>
      let expected := intersection mode a b start stop
      let actual := gate.trigger? mode start stop
      actual.isSome == expected.isSome &&
        (actual.bind fun hit => mode.fraction? hit.before hit.after) == expected

end GamelibTest.CrossingGate
