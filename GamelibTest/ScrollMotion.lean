import Gamelib.Interaction.ScrollMotion

open Gamelib
namespace GamelibTest.ScrollMotion

private def motion : Gamelib.ScrollMotion := ⟨(15,3),(4,10)⟩
#guard motion.distance == 18
#guard motion.ticks 0 == none
#guard motion.ticks 6 == some 3
#guard motion.ticks 5 == some 4
#guard (List.range 6).map (motion.atTick 5) ==
  [(15,3),(10,3),(5,3),(4,7),(4,10),(4,10)]
#guard (Gamelib.ScrollMotion.mk (4,10) (4,10)).ticks 0 == some 0

private def menu : Panel Nat Bool Unit Unit where
  viewport := ⟨10,20,6,6⟩
  widgets := [
    {id := 0,frame := ⟨12,22,2,2⟩,handle := fun _ _ => none},
    {id := 1,frame := ⟨15,25,1,1⟩,enabled := id,handle := fun _ _ => none}]

private def layout : FocusScroll Bool Nat where
  screen := fun _ => ⟨5,7,4,4⟩

#guard layout.arrival menu (true,1) (0,0) 3 == some 2
#guard layout.minimumSpeed menu (true,1) (0,0) 3 == some 2
#guard layout.arrival menu (true,1) (0,0) 0 == none
#guard layout.minimumSpeed menu (true,1) (0,0) 0 == none
#guard layout.arrival menu (true,1) (100,100) 0 == some 0
#guard layout.minimumSpeed menu (true,1) (100,100) 0 == some 0
#guard layout.arrival menu (false,1) (0,0) 100 == none

private def grid := (Rect.mk 0 0 3 3).points

-- Expand all allowed one-tick moves, including waits, before testing the endpoint.
private def reachable (speed : Nat) (start : Point2) : Nat → List Point2
  | 0 => [start]
  | n+1 =>
    let prev := reachable speed start n
    grid.filter fun q => prev.any fun p => CameraRig.travel p q ≤ speed

private def check (n : Nat) :=
  let initial := (n%3,n/3%3)
  let speed := n/9%4
  let limit := n/36%5
  let block := Rect.mk (5+n/180%4) (7+n/720%4) 1 1
  let extra := if n/2880 == 0 then [] else [Rect.mk 11 21 1 1]
  let rule := {layout with overlays := fun _ _ => [block], companions := fun _ _ => extra}
  let v : ScrollView := ⟨menu.viewport,layout.screen true⟩
  let works := (reachable speed initial limit).any fun p =>
    (Rect.mk 12 22 2 2 :: extra).all fun t => (v.window p).fits t && !(v.clip p t).overlaps block
  (rule.arrival menu (true,0) initial speed).any (· ≤ limit) == works &&
    (rule.minimumSpeed menu (true,0) initial limit).any (· ≤ speed) == works

#guard (List.range 5760).all check

end GamelibTest.ScrollMotion
