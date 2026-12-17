import Gamelib.Physics.Landing

namespace GamelibTest.Landing
open Gamelib Gamelib.Motion Gamelib.Motion.Jump

private def arc : Jump := ⟨6,2⟩
private def turn := steer (-2) [(3,4)]
private def floorTile : Platform Nat := ⟨0,0,⟨-2,14,by decide⟩⟩
private def shelf : Platform Nat := ⟨1,8,⟨5,6,by decide⟩⟩
private def step : Platform Nat := ⟨2,7,⟨6,7,by decide⟩⟩
private def seam : Platform Nat := ⟨3,8,⟨6,9,by decide⟩⟩
private def room := [floorTile,step,seam,shelf]
private def hits (x : Nat → Int) (deadline : Nat) :=
  (arc.landings x deadline room).map fun (p,t) => (p.id,t)

#guard (List.range 8).map turn == [0,4,8,12,10,8,6,4]
#guard
  let path := steer (-2) (List.replicate 100000 (1,3))
  path 100000 == 300000 && path 100002 == 299996
#guard hits turn 5 == []
#guard hits turn 6 == [(3,6),(1,6)]
#guard hits turn 7 == [(3,6),(1,6)]
#guard hits (steer 2 []) 7 == [(0,7)]
#guard hits (steer 4 []) 7 == []
#guard hits (steer (-2) [(0,7),(3,4),(2,-2)]) 7 == hits turn 7
#guard (arc.landings turn 10 ([] : List (Platform Nat))).isEmpty

#guard arc.crossingTime 8 6 == 11/2
#guard arc.crossingX turn 8 6 == 7
#guard arc.sweptContact? turn 6 shelf == none
#guard arc.sweptContact? turn 5 seam == none
#guard arc.sweptContact? turn 6 seam == some 6
#guard arc.sweptContact? turn 7 floorTile == some 7
#guard ((arc.sweptLandings turn 7 room).map fun (p,t) => (p.id,t)) == [(3,6)]
#guard ((arc.sweptLandings turn 7 [step,seam,seam]).map fun (p,_) => p.id) == [3,3]

private def drop : Jump := ⟨-3,0⟩
private def sliver : Platform Nat := ⟨4,-1,⟨-2,-1,by decide⟩⟩
#guard drop.contact? (steer (-4) []) 1 sliver == none
#guard drop.sweptContact? (steer (-4) []) 1 sliver == some 1
#guard drop.crossingTime (-1) 1 == 1/3
#guard drop.crossingX (steer (-4) []) (-1) 1 == -4/3
#guard drop.sweptContact? (steer (-6) []) 1 sliver == some 1
#guard drop.sweptContact? (steer (-7) []) 1 sliver == none

private def simulate (swept : Bool) (j : Jump) (x : Nat → Int) (deadline : Nat) : List (Nat × Nat) := Id.run do
  let mut y : Int := 0
  let mut dy := j.launch
  for n in [:deadline] do
    let next := y + dy
    let mut ids := []
    let mut top := next
    for p in room do
      if !(top ≤ p.height && p.height < y) then continue
      -- Compare integer distances after scaling by the vertical drop.
      let scaled := x n * (p.height-next) + x (n+1) * (y-p.height)
      let inside := if swept then
          p.span.first * (y-next) ≤ scaled && scaled ≤ p.span.last * (y-next)
        else decide (p.span.contains (x (n+1)))
      if inside then
        if p.height > top then ids := []
        top := p.height
        ids := (p.id,n+1) :: ids
    if !ids.isEmpty then return ids.reverse
    y := next
    dy := dy - j.gravity
  return []

private def compare : Bool := Id.run do
  for launch in [:10] do
    for gravity in [:6] do
      for change in [:9] do
        for speed in [:7] do
          let j : Jump := ⟨launch,gravity⟩
          let x := steer (-2) [(change,speed)]
          let result := (j.landings x 14 room).map fun (p,t) => (p.id,t)
          if result != simulate false j x 14 then return false
          let swept := (j.sweptLandings x 14 room).map fun (p,t) => (p.id,t)
          if swept != simulate true j x 14 then return false
  return true

#guard compare

end GamelibTest.Landing
