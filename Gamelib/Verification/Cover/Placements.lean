import Gamelib.Core.Foundation.Types
import Gamelib.Physics.Frame

namespace Gamelib.Cover

open Motion in
/-- Translate a shape at each supplied pivot after a quarter-turn rotation. -/
def placements (board pivots : List Point) (turns : List Rotation) (shape : List Point) :=
  let before := fun (a b : Point) => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let candidates := pivots.flatMap fun p => turns.map fun r =>
    (shape.map (Frame.world ⟨p,r⟩)).mergeSort before
  (candidates.filter fun cells =>
    !cells.isEmpty && cells.Nodup && cells.all board.contains).eraseDups

end Gamelib.Cover
