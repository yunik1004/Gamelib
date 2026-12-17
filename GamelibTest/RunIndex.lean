import Gamelib.Time.Runs.Index

namespace GamelibTest.RunIndex
open Gamelib

private def schedule := [Window.mk 8 12,Window.mk 1 4,Window.mk 4 6,
  Window.mk 8 12,Window.mk 2 5]
private def idx := Window.prepareRuns schedule
private def review := Window.mk 3 10

#guard idx.overlapping review == [Window.mk 1 6,Window.mk 8 12]
#guard idx.clipRuns review == [Window.mk 3 6,Window.mk 8 10]
#guard idx.gaps review == [Window.mk 6 8]
#guard idx.overlapping (Window.mk 6 8) == []
#guard idx.runAt? 4 == some (Window.mk 1 6)
#guard idx.runAt? 6 == none
#guard idx.coveredUntil 7 == 7
#guard idx.coveredUntil 1 == 6
#guard idx.coveredUntil 12 == 12
#guard idx.subtractRuns (Window.prepareRuns [Window.mk 5 9]) review ==
  [Window.mk 3 5,Window.mk 9 10]
#guard (Window.prepareRuns []).gaps review == [review]

private def windows := [Window.mk 2 3,Window.mk 0 2,Window.mk 0 1,
  Window.mk 1 2,Window.mk 1 3,Window.mk 0 3]
private def schedules := (List.range 64).map fun mask =>
  (windows.zipIdx.filter fun (_,i) => mask.testBit i).map Prod.fst

private def agrees (xs : List Window) : Bool :=
  let index := Window.prepareRuns xs
  let merged := Window.runs xs
  ((List.range 5).all fun t =>
    index.runAt? t == merged.find? (·.active t) &&
    index.coveredUntil t == Window.coveredUntil xs t) &&
  windows.all fun w =>
    index.overlapping w == merged.filter w.overlap &&
    index.clipRuns w == w.clipRuns xs &&
    index.gaps w == w.gaps xs &&
    schedules.all fun ys =>
      index.subtractRuns (Window.prepareRuns ys) w == w.subtractRuns xs ys

#guard schedules.all agrees

private def sparse (n : Nat) : Bool :=
  let index := Window.prepareRuns ((List.range n).map fun i => Window.mk (2*i) (2*i+1) (by omega))
  (List.range 1000).all fun i =>
    let t := 2*(n-i-1)
    index.runAt? t == some (Window.mk t (t+1) (by omega)) &&
      index.runAt? (t+1) == none

#guard sparse 100000

end GamelibTest.RunIndex
