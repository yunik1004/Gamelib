import Gamelib.Interaction.SpatialFocus
import Gamelib.Verification.Modal

namespace GamelibTest.SpatialFocus
open Gamelib Gamelib.Analog

private def tile (i x y : Nat) : Widget Nat Bool Unit Nat where
  id := i
  frame := ⟨x,y,4,4⟩
  handle _ _ := some i
  enabled on := i != 1 || on
  visible on := i != 2 || on

private def menu : Panel Nat Bool Unit Nat :=
  ⟨⟨0,0,40,40⟩,[tile 0 0 8,tile 1 4 8,tile 2 8 8,tile 3 12 8,tile 4 16 8]⟩

private def plan := menu.spatialPlan (fun _ i => i != 3)
  [("next",.east),("back",.west)] fun _ i key => if key == "pick" then some i else none

#guard (plan.moves true).step 0 "next" == some 1
#guard (plan.moves false).step 0 "next" == some 4
#guard (plan.moves false).step 1 "next" == none
#guard (plan.moves false).step 4 "next" == none
#guard (menu.focusPaths plan false 0 ["next","back"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨4,.found ["next"],.found ["back"]⟩]

private def game : System Bool Nat Nat :=
  ⟨false,fun _ i => some ⟨true,[i]⟩⟩

#guard match menu.controller game plan 0 with
  | .error _ => false
  | .ok c => match c.runFrom c.initial ["next","pick","back"] with
    | some out => out.state == (true,2) && out.signals == [4]
    | none => false

-- A missing direction leaves later bindings and finally activation available.
private def fallback := menu.spatialPlan (fun _ _ => true)
  [("cycle",.east),("cycle",.west),("edge",.east)]
  fun _ i _ => some i

#guard (fallback.moves true).step 1 "cycle" == some 2
#guard (fallback.moves true).step 4 "cycle" == some 3
#guard match menu.focusStep game fallback (false,4) "edge" with
  | .ok out => out.state == (true,4) && out.signals == [4]
  | .error _ => false
#guard match menu.focusStep game fallback (false,0) "edge" with
  | .ok out => out.state == (false,3) && out.signals == []
  | .error _ => false

private def pick (ws : List (Widget Nat Bool Unit Nat)) :=
  (({menu with widgets := ws}).spatialTarget (fun _ _ => true) true ⟨0,8,4,4⟩ .east).map Prod.fst

-- Identical centers do not move focus. Both cone boundaries are inclusive.
#guard pick [tile 0 0 8,tile 1 4 3] == none
#guard pick [tile 1 4 4,tile 2 4 12] == some 1
#guard pick [tile 2 4 12,tile 1 4 4] == some 2
#guard pick [tile 1 4 4,tile 2 5 8] == some 2
#guard pick [{tile 1 4 8 with frame := ⟨4,8,5,4⟩},tile 2 4 8] == some 2

-- Compare against direct screen-coordinate inequalities, including axes and ties.
private def inside (dx dy : Int) : Heading → Bool
  | .east => decide (dx > 0 ∧ -dx ≤ dy ∧ dy ≤ dx)
  | .west => decide (dx < 0 ∧ dx ≤ dy ∧ dy ≤ -dx)
  | .south => decide (dy > 0 ∧ -dy ≤ dx ∧ dx ≤ dy)
  | .north => decide (dy < 0 ∧ dy ≤ dx ∧ dx ≤ -dy)
  | .northEast => decide (dx ≥ 0 ∧ dy ≤ 0 ∧ dx > dy)
  | .northWest => decide (dx ≤ 0 ∧ dy ≤ 0 ∧ dx + dy < 0)
  | .southEast => decide (dx ≥ 0 ∧ dy ≥ 0 ∧ dx + dy > 0)
  | .southWest => decide (dx ≤ 0 ∧ dy ≥ 0 ∧ dx < dy)

#guard Heading.compass.all fun d => (List.range 17).all fun x => (List.range 17).all fun y =>
  d.ahead ⟨8,8,3,5⟩ ⟨x,y,3,5⟩ == inside ((x : Int)-8) ((y : Int)-8) d

-- Each mask removes a different subset of the eight neighbors.
private def ring : List (Nat × Nat) :=
  [(9,8),(10,6),(8,5),(5,5),(3,8),(4,12),(8,15),(16,16)]

private def compareMask (mask : Nat) (d : Heading) :=
  let ws := ring.zipIdx.map fun ((x,y),i) => tile i x y
  -- Distances from the center increase in declaration order.
  let expected := ring.zipIdx.find? fun ((x,y),i) =>
    mask.testBit i && inside ((x : Int)-8) ((y : Int)-8) d
  let board := {menu with widgets := tile 8 8 8 :: ws}
  let edges := board.spatialMoves (fun _ i => i == 8 || mask.testBit i) true [((),d)]
  edges.deterministic && edges.step 8 () == expected.map Prod.snd

#guard (List.range 256).all fun mask => Heading.compass.all (compareMask mask)

end GamelibTest.SpatialFocus
