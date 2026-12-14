import Gamelib.Logic.Contract
import Gamelib.Simulation.Workflow
import Gamelib.Simulation.Exchange

namespace GamelibTest.Contracts
open Gamelib

private def recipe : Exchange Nat := ⟨[(1,2),(1,2)], [(1,9)]⟩
#guard (recipe.settle (fun _ => 3)).isNone
#guard (recipe.settle (fun _ => 4)).map (· 1) == some 9
#guard (recipe.settle (fun _ => 4)).map (· 2) == some 4

private def submit := collectRound (C := Nat) [1,2] 3
#guard submit [⟨2,3,8⟩,⟨1,3,9⟩] == some [(1,9),(2,8)]
#guard submit [⟨1,3,9⟩,⟨2,3,8⟩] == some [(1,9),(2,8)]
#guard (submit [⟨2,3,8⟩,⟨2,3,9⟩]).isNone
#guard (submit [⟨2,2,8⟩,⟨1,3,9⟩]).isNone
#guard (submit [⟨2,3,8⟩,⟨9,3,9⟩]).isNone
#guard (submit [⟨1,3,9⟩]).isNone
#guard (collectRound [1,1] 3 [⟨1,3,8⟩,⟨1,3,9⟩]).isNone

private def flow : Workflow Nat Nat Nat := [
  Route.batch "spend" (fun _ n => n > 0) fun _ n =>
    [Effect.emit n, Effect.require (· ≥ n), Effect.update (· - n)],
  Route.batch "idle" (fun _ _ => true) fun _ _ => [Effect.emit 0]]

private def model := flow.system 5
private def bound : Contract Nat Nat Nat := Contract.increasesByAtMost "bound" id 0
private def same : Contract Nat Nat Nat := Contract.preserves "same" id

#guard flow.applicable 1 2 == ["spend", "idle"]
#guard (flow.dispatch 1 2).any fun (name, result) => name == "spend" && result.isNone
#guard (model.replay [1,0,4]).map (fun c => (c.state,c.signals)) == some (0,[1,0,4])
#guard (model.monitor [bound] [1,0,4]).isOk
#guard match model.monitor [bound] [1,5] with
  | .error f => f.index == 2 && f.before == 4 && f.outcome.isNone && f.violations.isEmpty
  | _ => false
#guard match model.monitor [bound,same] [0,2,8] with
  | .error f => f.index == 2 && f.outcome.isSome && f.violations == ["same"]
  | _ => false


private def retries : Gamelib.Retry := ⟨2,by decide⟩
#guard retries.next 0 1 false (some 1) == some (0,2)
#guard retries.next 0 1 true (some 1) == some (1,1)
#guard retries.next 0 2 false (some 1) == some (1,1)
#guard (retries.next 0 2 false none).isNone

end GamelibTest.Contracts
