import Gamelib.Physics.Contact
import Gamelib.Physics.Drag
import Gamelib.Physics.Capsule

namespace GamelibTest.Contact
open Gamelib Motion

private def box (p : Point) : Body := ⟨⟨2,2⟩,p⟩
private def center := box (0,0)
#guard center.contact (box (3,0)) == some ⟨(-1,0),1⟩
#guard (center.separate (box (3,0)) 2).center == (-3,0)
#guard (center.separate (box (0,-3))).center == (0,1)
#guard (center.contact (box (4,0))).isNone
#guard (center.contact (box (3,0))).any (·.inward (1,0))
#guard (center.separate center).center == (4,0)
#guard (center.separate ⟨⟨5,6⟩,(0,0)⟩).center == (7,0)

private def zero : Vec3 := ⟨0,0,0⟩
private def sphere (x y z : Int) : Capsule := ⟨⟨x,y,z⟩,⟨x,y,z⟩,1⟩
private def origin := sphere 0 0 0
private def travel : Vec3 := ⟨10,0,0⟩
#guard origin.sweep travel (sphere 5 0 0) zero 12 |>.any fun (a,b) =>
  a ≤ 3/10 && 3/10 ≤ b && b-a ≤ 1/4096
#guard origin.sweep travel (sphere 5 0 0) travel == none
#guard origin.sweep travel (sphere 5 0 3) zero == none
#guard origin.sweep travel (sphere 5 0 2) zero |>.any (·.2 == 1/2)
#guard !origin.enters travel (sphere 5 0 2) zero
#guard origin.enters travel (sphere 12 0 0) zero
#guard origin.enters travel (sphere 5 0 0) zero
#guard origin.sweep travel origin zero == some (0,0)
#guard origin.normal origin == none
#guard origin.normal (sphere 2 0 0) == some (-2,0,0)
#guard !origin.inward (sphere 2 0 0) ⟨-1,0,0⟩

-- Both closest points lie strictly inside their respective segments.
private def a : Capsule := ⟨⟨0,-5,-5⟩,⟨0,5,5⟩,1⟩
private def b : Capsule := ⟨⟨5,-5,5⟩,⟨5,5,-5⟩,1⟩
#guard a.normal b == some (-5,0,0)
#guard a.sweep ⟨5,0,0⟩ b ⟨-5,0,0⟩ 10 |>.any fun (l,h) =>
  l ≤ 3/10 && 3/10 ≤ h && h-l ≤ 1/1024
#guard a.touches ⟨⟨2,-2,-2⟩,⟨2,2,2⟩,1⟩
#guard !a.touches ⟨⟨2,6,6⟩,⟨2,7,7⟩,1⟩

#guard damp 10 0 10 0 == some 10
#guard damp 10 1 0 0 == some 10
#guard damp 10 1 1 (1/1000000) 10 |>.any fun v => 367879/100000 < v && v < 367880/100000
#guard damp (-1) 1 2 (1/1000000) 10 |>.any fun v => -136/1000 < v && v < -135/1000
#guard damp 1 1 1 (1/1000000) 1 == none
#guard damp 1 (-1) 1 1 == none
#guard damp 1 1 (-1) 1 == none
#guard damp 1 1 1 (-1) == none

end GamelibTest.Contact
