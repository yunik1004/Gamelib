import Gamelib.Presentation.BendBounds

namespace GamelibTest.BendBounds
open Gamelib Gamelib.Animation.TwoBone

private def elbow : Bend := ⟨⟨1,0,0⟩,⟨0,1,0⟩,24⟩
private def pose : Rigid3 := ⟨⟨10,0,2⟩,{q := ⟨1,0,0,1⟩}⟩

#guard elbow.world pose == ⟨⟨10,1,2⟩,⟨-1,0,0⟩,24⟩
#guard ((elbow.world pose).bounds? 1000).any fun box =>
  box.x.first == 5101/1000 && box.x.last == 2551/500 &&
    box.y.first == 1 && box.y.last == 1 && box.z.first == 2 && box.z.last == 2
#guard (elbow.bounds? 0).isNone
#guard ({elbow with radicand := -1}.bounds? 100).isNone
#guard (({elbow with radicand := 9/4} : Bend).bounds? 1).any fun box =>
  box.y.first == 3/2 && box.y.last == 3/2
#guard
  let b : Bend := ⟨⟨-3,1,0⟩,⟨1/2,-2,3⟩,2⟩
  (List.range 40).all fun i => (b.bounds? (i+1)).any fun box =>
    (List.range 11).all fun j =>
      let r := box.root.first + (box.root.last - box.root.first) * (j : Rat) / 10
      decide (box.contains (b.atScale r)) &&
        (b.world pose).atScale r == pose.point (b.atScale r)

end GamelibTest.BendBounds
