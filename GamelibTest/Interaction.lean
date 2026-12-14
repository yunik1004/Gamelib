import Gamelib.Interaction.Interface
import Gamelib.Time.Schedule

namespace GamelibTest.Interaction
open Gamelib

private def button (id : Nat) (enabled : Bool) : Widget Nat Bool Unit Nat where
  id := id
  frame := ⟨1,1,2,2⟩
  visible active := id == 1 || active
  enabled _ := enabled
  handle _ _ := some id

private def panel : Panel Nat Bool Unit Nat :=
  ⟨⟨0,0,3,3⟩, [button 1 true, button 2 false]⟩
#guard panel.valid
#guard !({panel with widgets := [button 1 true, button 1 false]} : Panel Nat Bool Unit Nat).valid
#guard panel.binding.resolve false ⟨(),(),(2,2)⟩ == some 1
#guard panel.binding.resolve true ⟨(),(),(2,2)⟩ == none
#guard panel.binding.resolve false ⟨(),(),(3,2)⟩ == none
#guard panel.focusOrder true == [1]
#guard panel.conflicts true == [(1,2)] && (panel.conflicts false).isEmpty
#guard panel.smallTargets true (2,3) == [1] && (panel.smallTargets true (2,2)).isEmpty

private def closed : Interval Nat := ⟨1,3,by decide⟩
private def slot : Window := ⟨1,3,by decide⟩
#guard during closed (· == true) [⟨3,true⟩]
#guard !during closed (· == true) [⟨3,false⟩,⟨4,true⟩]
#guard slot.active 1 && !slot.active 3
#guard conflictsWith ⟨1,"A",slot⟩ ⟨1,"B",{start := 2, stop := 5}⟩
#guard !conflictsWith ⟨1,"A",slot⟩ ⟨1,"B",{start := 3, stop := 5}⟩
#guard !conflictsWith ⟨1,"A",slot⟩ ⟨2,"B",slot⟩
#guard continuousHold 4 10 3 1 == 0 && continuousHold 4 10 4 1 == 11
private def cycle : Cycle := ⟨3,2,by decide⟩
#guard cycle.count 2 == 0 && cycle.count 3 == 1 && cycle.count 5 == 2
#guard (prioritize (· % 2) [⟨2,0⟩,⟨1,3⟩,⟨1,1⟩,⟨1,4⟩]).map Timed.event == [4,3,1,0]

end GamelibTest.Interaction
