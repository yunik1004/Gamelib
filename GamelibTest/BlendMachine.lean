import Gamelib.Presentation.BlendMachine

namespace GamelibTest.BlendMachine
open Gamelib Gamelib.Animation

private def machine : BlendMachine Nat Bool Nat where
  initial := 0
  routes s := if s = 0 then [⟨1,id,2,4⟩,⟨2,id,2,0⟩] else [⟨0,fun _ => true,0,0⟩]
  pose s t b := {position := ⟨s*10,t,b⟩}

private def ready := machine.start.advance 2
private def fade := machine.trigger ready true
#guard machine.trigger (machine.start.advance 1) true == machine.start.advance 1
#guard machine.trigger ready false == ready
#guard fade == ⟨1,0,some (0,2,4)⟩
#guard machine.trigger (fade.advance 3) true == fade.advance 3
#guard (machine.sample fade 8).position == ⟨0,2,8⟩
#guard (machine.sample (fade.advance 2) 8).position == ⟨5,3,8⟩
#guard (machine.sample (fade.advance 4) 8).position == ⟨10,4,8⟩
#guard (fade.advance 3).advance 6 == fade.advance 9
#guard machine.trigger (fade.advance 4) false == machine.start

end GamelibTest.BlendMachine
