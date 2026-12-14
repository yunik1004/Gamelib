import Gamelib.Core.Probability

namespace GamelibTest.Probability
open Gamelib

private def coin : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
private def mix := coin.bind fun a => if a then .certain true else
  ⟨[(true,1),(false,2),(true,0)],by decide⟩
#guard mix.probability id == 2/3
#guard mix.variance (fun x => if x then 1 else 0) == 2/9
#guard (mix.given id).map (·.probability id) == some 1
#guard (mix.given fun _ => false).isNone
#guard mix.compact.entries == [(true,2),(false,1)]
#guard (coin.evolve (fun _ => coin) 1000).entries == coin.entries
#guard ((Distribution.certain false).evolve (fun x => if x then .certain true else coin) 10).probability id == 1023/1024

end GamelibTest.Probability

namespace GamelibTest.Probability
open Gamelib

private def weights : Distribution Nat := ⟨[(2,3),(3,2),(5,1)],by decide⟩
private def roll (n : Nat) : Distribution Bool := ⟨[(true,1),(false,n)],by simp; omega⟩
#guard (weights.bind roll).entries ==
  [(true,72),(false,144),(true,36),(false,108),(true,12),(false,60)]

end GamelibTest.Probability
