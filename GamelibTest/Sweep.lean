import Gamelib.Physics.Sweep

namespace GamelibTest.Sweep
open Gamelib.Motion
private def body (x y : Int) : Body := ⟨⟨1,1⟩,(x,y)⟩
private def atZero := body 0 0
#guard atZero.sweep (10,0) (body 5 0) (0,0) == some (3/10,7/10)
#guard atZero.sweep (5,0) (body 5 0) (-5,0) == some (3/10,7/10)
#guard atZero.sweep (-10,0) (body (-5) 0) (0,0) == some (3/10,7/10)
#guard (atZero.sweep (10,0) (body 5 2) (0,0)).isNone
#guard (atZero.sweep (3,0) (body 5 0) (0,0)).isNone
#guard atZero.sweep (3,4) atZero (3,4) == some (0,1)
private def walls := [(0,body 5 0),(1,body (-4) 0),(2,body 0 3)]
private def index := SpatialIndex.build 2 walls
#guard (index.region (body 5 0) [] 0).isNone
#guard index.blocked atZero (10,0)
#guard (index.region atZero [(1,0),(-1,0),(10,0)] 3).any fun r =>
  r.complete && r.paths.size == 6 && (r.route (3,0)).map List.length == some 3

#guard [0,1,2,6].all fun size =>
  let grid := SpatialIndex.build (size+1) walls (by omega)
  (List.range 15).all fun i => (List.range 11).all fun j =>
    let q := body (Int.ofNat i - 7) (Int.ofNat j - 5)
    (grid.query q).mergeSort == (walls.filterMap fun (id,w) =>
      if overlaps w.box w.center q.box q.center then some id else none)

end GamelibTest.Sweep
