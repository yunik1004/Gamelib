import Gamelib.Simulation.Prediction.Snapshot

namespace GamelibTest.PredictionSnapshot
open Gamelib Gamelib.System.Prediction

private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step n a := if n + a > 50 then none else some ⟨n+a,[n+a]⟩

private def recover (xs : List Nat) (tick base : Nat) := do
  let p ← (Live.start game 2 0 xs).toOption
  let r ← (p.restore ⟨tick,base⟩).toOption
  return (r.first,r.provisional,r.forecast.state,r.forecast.signals)

#guard recover [4,5,6] 4 30 == some (4,[6],36,[36])
#guard recover [4,5,6] 5 30 == recover [1] 5 30
#guard recover [1] 5 30 == some (5,[],30,[])
#guard recover [1] 2 30 == some (2,[1],31,[31])
#guard recover [1] 1 30 == none
#guard recover [1,2] 3 49 == none

end GamelibTest.PredictionSnapshot
