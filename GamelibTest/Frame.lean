import Gamelib.Physics.Frame

namespace GamelibTest.Frame
open Gamelib.Motion

private def origin : Point := (5,-4)
private def p : Point := (2,3)

#guard (Frame.mk origin .identity).world p == (7,-1)
#guard (Frame.mk origin .left).world p == (2,-2)
#guard (Frame.mk origin .half).world p == (3,-7)
#guard (Frame.mk origin .right).world p == (8,-6)
#guard (Frame.mk origin .left).localPoint (2,-2) == p
#guard (Frame.mk origin .left).localPoint (8,-6) != p

example (a b : Frame) (x : Point) :
    a.localPoint (b.world (b.localPoint (a.world x))) = x := by
  rw [Frame.world_localPoint,Frame.roundTrip]

end GamelibTest.Frame
