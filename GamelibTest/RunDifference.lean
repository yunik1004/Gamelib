import Gamelib.Time.Runs.Difference

namespace GamelibTest.RunDifference
open Gamelib

private def view := Window.mk 2 12
private def shown := [Window.mk 9 14,Window.mk 0 6,Window.mk 5 8,Window.mk 0 6]
private def blocked := [Window.mk 10 11,Window.mk 4 5,Window.mk 7 9]

#guard view.intersect? (Window.mk 0 2) == none
#guard view.intersect? (Window.mk 12 13) == none
#guard view.intersect? (Window.mk 11 13) == some (Window.mk 11 12)
#guard view.clipRuns shown == [Window.mk 2 8,Window.mk 9 12]
#guard view.subtractRuns shown blocked ==
  [Window.mk 2 4,Window.mk 5 7,Window.mk 9 10,Window.mk 11 12]
#guard view.subtractRuns blocked shown == [Window.mk 8 9]
#guard view.subtractRuns shown shown == []
#guard view.subtractRuns [Window.mk 0 2] blocked == []
#guard view.subtractRuns shown [] == view.clipRuns shown
#guard view.gaps (view.gaps shown) == view.clipRuns shown

private def schedules : List (List Window) :=
  let slots := [[]] ++ (List.range 4).flatMap fun i =>
    (List.range 5).filterMap fun j => if h : i < j then some [Window.mk i j h] else none
  slots.flatMap fun a => slots.map (a ++ ·)

private def agrees (w : Window) (xs ys : List Window) : Bool :=
  let actual := w.subtractRuns xs ys
  let covered := fun (ws : List Window) t => ws.any (·.active t)
  actual == Window.commonRuns xs (w.gaps ys) &&
    w.clipRuns xs == Window.commonRuns [w] xs &&
    (List.range 5).all fun t =>
      covered actual t == (w.active t && covered xs t && !covered ys t)

#guard schedules.length == 121
#guard schedules.all fun xs => schedules.all (agrees (Window.mk 1 3) xs)

private def far := 10^40
#guard (Window.mk 0 (far+1) (by omega)).subtractRuns
  [Window.mk 0 (far+1) (by omega)] [Window.mk 1 far] ==
  [Window.mk 0 1,Window.mk far (far+1) (by omega)]

end GamelibTest.RunDifference
