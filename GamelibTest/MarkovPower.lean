import Gamelib.Verification.Markov.Power

open Gamelib
namespace GamelibTest.MarkovPower

def toggle : Chain Bool := ⟨[true,false],fun x => .certain (!x)⟩
def drop : Chain Bool := ⟨[true,false],fun _ => ⟨[(false,1),(true,1)],by decide⟩⟩
#guard toggle.withinFast id 0 false == 0
#guard toggle.withinFast id 2 false == 1
#guard ((toggle.power 2).run false).probability id == 0
#guard ((toggle.power (10^12+1)).run false).probability id == 1
#guard ((drop.power (10^12)).run false).probability id == 1/2
#guard drop.withinFast id 1000 false == 1 - 1/(2^1000)
#guard (List.range 10).all fun n =>
  let sparse := {drop with states := [false]}
  sparse.withinFast id n false == drop.within id n false
#guard ((drop.power 100).runMany [false,true,false]).map (·.probability id) == [1/2,1/2,1/2]

end GamelibTest.MarkovPower
