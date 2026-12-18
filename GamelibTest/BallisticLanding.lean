import Gamelib.Physics.BallisticLanding

namespace GamelibTest.BallisticLanding
open Gamelib.Motion

private def shot : Flight := ⟨0,0,1,4,2,1/2⟩
private def deck : MovingTop := {x := 4,y := 0,halfWidth := 1/2,stop := 4}
private def near := {deck with x := 3,y := 2}
private def hit := shot.crossing? near
#guard hit == some ⟨2,2,by decide⟩
#guard (hit.bind (·.bounds? 10)) == some (17/5,7/2)
#guard (shot.first? [(0,deck),(1,near),(2,near)]).map Prod.fst == some 1
#guard (shot.crossing? {deck with start := 4}).isSome
#guard (shot.crossing? {deck with stop := 399/100}).isNone
#guard (shot.crossing? {deck with x := 5}).isNone
#guard (shot.crossing? {deck with y := 4,x := 2}).isNone
#guard (shot.crossing? {deck with x := 0,vx := 1,vy := 1}) == some ⟨3/2,9/4,by decide +kernel⟩
#guard (shot.crossing? {deck with x := 1,vy := 3}).isNone
#guard ({shot with gravity := 0}.crossing? deck).isNone
#guard (shot.first? ([] : List (Nat × MovingTop))).isNone

private def roots : List LandingTime := [⟨-2,1,by decide⟩,⟨0,0,by decide⟩,
  ⟨-1,2,by decide⟩,⟨1,0,by decide⟩,⟨0,2,by decide⟩,⟨0,3,by decide⟩]
#guard roots.zipIdx.all fun (a,i) => roots.zipIdx.all fun (b,j) =>
  a.before b == decide (i < j)
#guard !(LandingTime.mk 1 1 (by decide)).before ⟨0,4,by decide⟩
#guard !(LandingTime.mk 0 4 (by decide)).before ⟨1,1,by decide⟩

end GamelibTest.BallisticLanding
