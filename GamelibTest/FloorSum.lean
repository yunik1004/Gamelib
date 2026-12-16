import Gamelib.Core.FloorSum

namespace GamelibTest.FloorSum
open Gamelib.Series

#guard (List.range 12).all fun n => (List.range 12).all fun step =>
  (List.range 12).all fun base => (List.range 12).all fun denom =>
    floorSum n step base denom ==
      ((List.range n).map fun i => (step*i+base)/denom).sum

private def big := 10^50
#guard floorSum (3*big) 2 3 3 == 3*big*big+big
#guard floorSum big 0 23 7 == 3*big
#guard floorSum big 23 0 0 == 0
#guard floorSum 0 big big 1 == 0
#guard floorSum big (big-1) 0 big == (big-1)*(big-2)/2

end GamelibTest.FloorSum
