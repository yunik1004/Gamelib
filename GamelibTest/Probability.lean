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

private def repeats : Distribution Nat :=
  ⟨[(1,0),(2,6),(1,4),(2,2),(3,0)],by decide⟩

#guard repeats.compact.entries == [(1,1),(2,2)]
#guard repeats.draw ⟨0,by decide⟩ == 2
#guard repeats.compact.draw ⟨0,by decide⟩ == 1
#guard repeats.compact.expectation (fun x => if x == 1 then -1 else 1/2) == 0
#guard repeats.compact.variance (fun x => if x == 1 then -1 else 1/2) == 1/2
#guard repeats.compact.probability (· == 3) == 0
#guard repeats.compact.compact.entries == repeats.compact.entries

private def weights : Distribution Nat := ⟨[(2,3),(3,2),(5,1)],by decide⟩
private def roll (n : Nat) : Distribution Bool := ⟨[(true,1),(false,n)],by simp; omega⟩
#guard (weights.bind roll).entries ==
  [(true,72),(false,144),(true,36),(false,108),(true,12),(false,60)]

#guard (weights.bind roll).probability id == 5/18
#guard (weights.bind roll).probability id == weights.expectation (fun n => (roll n).probability id)
#guard (repeats.bind roll).probability id == 7/18
#guard (coin.productWith mix (· && ·)).probability id == 1/3
#guard (coin.productWith mix (· && ·)).entries.map Prod.snd == [3,1,2,0,3,1,2,0]

private def flip (x : Bool) := if x then roll 2 else roll 1
#guard (coin.evolve flip 0).probability id == 1/2
#guard (coin.evolve flip 2).probability id == 31/72

private def history : Distribution Nat :=
  ⟨[(1,0),(2,3),(0,5),(1,2),(3,0),(2,1)],by decide⟩

private def score (x : Nat) : Rat := (x : Rat) - 3/2
private def keep (x : Nat) := x != 0

#guard (history.given keep).map (·.entries) == some [(1,0),(2,3),(1,2),(3,0),(2,1)]
#guard (history.given keep).map (·.expectation score) == some (1/6)
#guard (history.given keep).map (·.probability (· == 1)) == some (1/3)
#guard (history.given (· == 3)).isNone
#guard (history.given (· == 4)).isNone
#guard ((history.given keep).bind (·.given (· == 0))).isNone

private def agreesWithTickets (mask : Nat) :=
  let p := fun k => mask.testBit k
  let picked := ((List.range 11).filterMap history.draw?).filter p
  match history.given p with
  | none => picked.isEmpty
  | some sub =>
    sub.expectation score == (picked.map score).sum / (picked.length : Rat) &&
      (List.range 13).all fun i =>
        sub.draw? i == picked[i]? &&
        sub.draw? i == (history.ticketFor p i).bind history.draw?

#guard (List.range 16).all agreesWithTickets

end GamelibTest.Probability
