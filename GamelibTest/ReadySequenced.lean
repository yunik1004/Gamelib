import Gamelib.Simulation.ReadyCheck.Delivery

namespace GamelibTest.ReadySequenced
open Gamelib

private abbrev Lobby := ReadyCheck.Sequenced Nat
private def start : Lobby := {lobby := {players := [2,1],round := 8}}

#guard (start.submit 1 0 ⟨1,8,false⟩).any fun s => s.latest 1 == some 0
#guard (start.submit 1 12 ⟨2,8,true⟩).isNone
#guard (start.submit 3 12 ⟨3,8,true⟩).isNone
#guard (start.submit 1 12 ⟨1,7,true⟩).isNone
#guard (start.submit 1 12 ⟨1,9,true⟩).isNone

private def ready := start.submit 1 5 ⟨1,8,true⟩
#guard (ready.bind (·.submit 1 4 ⟨1,8,false⟩)).isNone
#guard (ready.bind (·.submit 1 5 ⟨1,8,false⟩)).isNone
#guard (ready.bind (·.submit 1 5 ⟨1,8,true⟩)).isNone
#guard (ready.bind (·.submit 1 6 ⟨1,8,false⟩)).any fun s =>
  s.lobby.ready.isEmpty && s.latest 1 == some 6 &&
    (s.submit 1 5 ⟨1,8,true⟩).isNone

private def both := ready.bind (·.submit 2 0 ⟨2,8,true⟩)
#guard both.any fun s => s.latest 1 == some 5 && s.latest 2 == some 0
#guard (both.bind (·.advance (· != 1))).isNone
private def advanced := both.bind (·.advance (fun _ => true))
#guard advanced.any fun s =>
  s.lobby == {players := [2,1],round := 9} && s.latest 1 == none && s.latest 2 == none
#guard (advanced.bind (·.submit 1 99 ⟨1,8,false⟩)).isNone
#guard (advanced.bind (·.submit 1 0 ⟨1,9,true⟩)).isSome

private abbrev Packet := ReadyCheck.Sequenced.Packet Nat
private def packets : List Packet :=
  [⟨2,8,⟨1,8,true⟩⟩,⟨1,7,⟨1,7,true⟩⟩,⟨3,9,⟨3,8,true⟩⟩] ++
    [1,2].flatMap fun player => [0,1,3].flatMap fun serial =>
      [true,false].map fun choice => ⟨player,serial,⟨player,8,choice⟩⟩

private def histories : Nat → List (List Packet)
  | 0 => [[]]
  | n+1 =>
    let tails := histories n
    packets.flatMap fun row => tails.map (row :: ·)

-- Select the first occurrence of the highest valid serial for this player.
private def reference (xs : List Packet) (p : Nat) : Option (Nat × Bool) :=
  let votes := xs.filterMap fun ⟨auth,serial,vote⟩ =>
    if auth == p && vote.sender == p && vote.round == 8 then some (serial,vote.choice) else none
  votes.find? fun (serial,_) => votes.all fun other => other.1 ≤ serial

private def compare (xs : List Packet) :=
  let result := start.deliver xs
  result.latest 3 == none && !result.lobby.ready.contains 3 &&
    [1,2].all fun p =>
      let best := reference xs p
      result.latest p == best.map Prod.fst && result.lobby.ready.contains p == best.any Prod.snd

#guard (List.range 5).all fun n => (histories n).all compare

-- Player 2 votes once. Player 1 then changes their vote 100,000 times.
private def longStream :=
  let lobby : Lobby := {lobby := {players := [1,2,3],round := 8}}
  let updates : List Packet := (List.range 100000).map fun i =>
    ⟨1,i,⟨1,8,i % 2 == 1⟩⟩
  lobby.deliver (⟨2,17,⟨2,8,true⟩⟩ :: updates)

#guard
  let result := longStream
  result.latest 3 == none && result.latest 2 == some 17 && result.latest 1 == some 99999 &&
    result.tracked.length == 2 && result.tracked == [1,2] &&
    result.lobby.missing (fun _ => true) == [3] && (result.submit 2 16 ⟨2,8,false⟩).isNone

end GamelibTest.ReadySequenced
