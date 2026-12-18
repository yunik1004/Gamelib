import Gamelib.Simulation.Prediction.Recovery

namespace GamelibTest.PredictionRecovery
open Gamelib

private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step n a := if a > 10 then none else some ⟨n+a,[a,n+a]⟩

private def result (guess : List Nat) (packets : List (Nat × Nat)) := do
  let p ← (game.predict [5] guess).toOption
  let next ← (p.correctMany packets).toOption
  return (p.missingTicks packets,next.inputs,next.output.state,next.output.signals)

private def expected := some (([] : List Nat),[5,1,2,3],11,[5,5,1,6,2,8,3,11])
#guard result [9,9,9] [(3,3),(1,1),(3,3),(2,2)] == expected
#guard result [0,0,0] [(1,1),(2,2),(3,3)] == expected
#guard result [0,0,0] [(2,2)] == some ([1,3],[5,0,2,0],7,[5,5,0,5,2,7,0,7])
#guard result [] [] == some ([],[5],5,[5,5])
#guard (game.predict [5] [1,2,3]).toOption.any fun p =>
  p.missingTicks [(0,1),(2,2),(4,4)] == [1,3]
#guard (result [9] [(0,2)]).isNone
#guard (result [9] [(2,2)]).isNone
#guard (result [9] [(1,11)]).isNone
-- Conflicting copies violate the server assumption, even with complete delivery.
#guard result [0] [(1,1),(1,2)] != result [0] [(1,2),(1,1)]

end GamelibTest.PredictionRecovery
