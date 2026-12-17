import Gamelib.Time.Runs.Gaps
import Gamelib.Time.Runs.Intersection

namespace GamelibTest.RunScans
open Gamelib

private def view := Window.mk 2 12
private def xs := [Window.mk 10 15,Window.mk 0 4,Window.mk 6 8,Window.mk 3 4]
private def ys := [Window.mk 4 6,Window.mk 7 10,Window.mk 2 3]

#guard view.gaps xs == [Window.mk 4 6,Window.mk 8 10]
#guard view.gaps [] == [view]
#guard Window.commonRuns xs ys == [Window.mk 2 3,Window.mk 7 8]
#guard Window.commonRuns [] ys == []
#guard Window.commonRuns xs [] == []
#guard Window.commonRuns xs (view.gaps xs) == []

private def alternating (n : Nat) : Bool :=
  let ticks := List.range n
  let left := ticks.map fun i => Window.mk (3*i) (3*i+2) (by omega)
  let right := ticks.map fun i => Window.mk (3*i+1) (3*i+3) (by omega)
  let w := Window.mk 0 (3*n+1) (by omega)
  let gaps := w.gaps left
  let common := Window.commonRuns left right
  gaps == (ticks.map fun i => Window.mk (3*i+2) (3*i+3) (by omega)).dropLast ++
      [Window.mk (3*n-1) (3*n+1) (by omega)] &&
    common == ticks.map fun i => Window.mk (3*i+1) (3*i+2) (by omega)

#guard alternating 0
#guard alternating 100000

end GamelibTest.RunScans
