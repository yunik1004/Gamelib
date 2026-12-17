import Gamelib.Space.Interpolation.Timed

namespace GamelibTest.InterpolationTimed
open Gamelib Gamelib.CameraRig

private def slide (x y : Nat) : Tween :=
  ⟨.ofRect ⟨x,0,1,1⟩,.ofRect ⟨y,0,1,1⟩⟩

private def crossing (a : Tween) (w : Window) (b : Tween) (v : Window) :=
  (a.overlapAt w b v).map fun c => (c.enter,c.leave,c.witness)

#guard crossing (slide 0 4) ⟨0,4,by decide⟩ (slide 8 0) ⟨1,3,by decide⟩ == some (11/5,13/5,12/5)
#guard crossing (slide 8 0) ⟨1,3,by decide⟩ (slide 0 4) ⟨0,4,by decide⟩ == some (11/5,13/5,12/5)
#guard crossing (slide 0 4) ⟨0,4,by decide⟩ (slide 2 2) ⟨2,5,by decide⟩ == some (2,3,5/2)
#guard crossing (slide 1 1) ⟨0,2,by decide⟩ (slide 1 1) ⟨2,5,by decide⟩ == none
#guard crossing (slide 1 1) ⟨0,2,by decide⟩ (slide 1 1) ⟨3,5,by decide⟩ == none
#guard crossing (slide 0 4) ⟨0,4,by decide⟩ (slide 1 5) ⟨0,4,by decide⟩ == none
#guard crossing (slide 1 1) ⟨10^30,10^30+3,by decide⟩ (slide 1 1) ⟨10^30+1,10^30+2,by decide⟩ ==
  some ((10 : Rat)^30+1,(10 : Rat)^30+2,(10 : Rat)^30+3/2)

-- At t = i/8, scale both unit squares by 32 to compare integer edges.
private def staggered (n : Nat) :=
  let x := n%5
  let y := n/5%5
  let u := n/25%5
  let v := n/125
  let hit := (slide x y).overlapAt ⟨0,4,by decide⟩ (slide u v) ⟨1,3,by decide⟩
  (List.range 33).all fun i =>
    let a := (32-i)*x+i*y
    let b := 2*((24-i)*u+(i-8)*v)
    let t := (i : Rat)/8
    (hit.any fun c => c.enter < t && t < c.leave) ==
      (8 < i && i < 24 && a < b+32 && b < a+32)

#guard (List.range 625).all staggered

end GamelibTest.InterpolationTimed
