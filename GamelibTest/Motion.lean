import Gamelib.Physics.Motion

namespace GamelibTest.Motion
open Gamelib.Motion

private def box : Box := ⟨2, 3⟩
#guard overlaps box (-1, 0) box (2, 5)
#guard !overlaps box (-1, 0) box (3, 0)
#guard !overlaps ⟨0, 3⟩ (0, 0) box (0, 0)
#guard !overlaps box (0, 0) ⟨2, 0⟩ (0, 0)

private def path : Walker := ⟨(0, 0), [(0, 2), (3, 2)], true⟩
#guard (path.step 0).horizontal
#guard (path.step 5).pos == (0, 2)
#guard !(path.step 5).horizontal
#guard ((path.step 5).step 3).pending.isEmpty
#guard (({path with pending := [(0, 0)]} : Walker).step 1).horizontal
#guard approach 5 (-2) 8 == -2

end GamelibTest.Motion
