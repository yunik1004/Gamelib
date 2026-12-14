import Gamelib.Simulation.Session

namespace GamelibTest.Session
open Gamelib
private def game : Session Nat (List Nat) Nat where
  players := [2,1]
  authorized := fun _ p a => a ≤ p
  resolve := fun s orders => some (s ++ orders.map Prod.snd)

private def start : Snapshot (List Nat) := ⟨0,[]⟩
private def first : List (Nat × Submission Nat Nat) := [(1,⟨1,0,1⟩),(2,⟨2,0,2⟩)]
private def finish : Snapshot (List Nat) := ⟨2,[2,1,1,0]⟩
private def rounds := [first,[(2,⟨2,1,1⟩),(1,⟨1,1,0⟩)]]
#guard game.advance start first == some ⟨1,[2,1]⟩
#guard game.advance start first.reverse == game.advance start first
#guard (game.advance start [(1,⟨2,0,2⟩),(2,⟨1,0,1⟩)]).isNone
#guard (game.advance start [(1,⟨1,0,2⟩),(2,⟨2,0,2⟩)]).isNone
#guard (game.advance start [(1,⟨1,0,1⟩),(1,⟨1,0,1⟩)]).isNone
#guard (game.replay start [first,first]).isNone
#guard game.reconnect 1 start finish rounds == some finish
#guard (game.reconnect 3 start finish rounds).isNone
#guard (game.reconnect 1 start finish [first]).isNone
#guard (game.reconnect 1 start ⟨2,[]⟩ rounds).isNone

private def issue (session : Session Nat (List Nat) Nat)
    (packets : List (Nat × Submission Nat Nat)) :=
  match session.checkRound start packets with
  | .ok _ => none
  | .error e => some e

#guard issue game [(1,⟨2,0,1⟩)] == some (.identity 1 2)
#guard issue game [(1,⟨1,0,1⟩),(2,⟨2,1,2⟩)] == some (.wrongTurn 2 1)
#guard issue game [(1,⟨1,0,3⟩),(2,⟨2,0,2⟩)] == some (.unauthorized 1)
#guard issue game [(1,⟨1,0,1⟩),(1,⟨1,0,0⟩),(3,⟨3,0,1⟩)] ==
  some (.participants [2] [1] [3])
#guard issue game [] == some (.participants [2,1] [] [])
#guard issue {game with players := []} [] == some .invalidRoster
#guard issue {game with players := [1,1]} first == some .invalidRoster
#guard issue {game with resolve := fun _ _ => none} first == some .rejected
#guard (game.replayChecked start rounds).toOption == some finish
#guard (game.replayChecked finish []).toOption == some finish
#guard match game.replayChecked start (rounds ++ [first,[]]) with
  | .error e => e.before == finish && e.issue == .wrongTurn 1 0
  | _ => false
#guard game.replay start (rounds.map List.reverse) == some finish
#guard (game.replay start rounds.reverse).isNone

-- Enumerate all pairs of submissions, including spoofed senders, stale turns,
-- players outside the roster and commands above the player's allowance.
private def packets : List (Nat × Submission Nat Nat) :=
  [1,2,3].flatMap fun p => [1,2,3].flatMap fun sender =>
    [0,1].flatMap fun turn => [0,1,2,3].map fun choice => (p,⟨sender,turn,choice⟩)

#guard packets.all fun x => packets.all fun y =>
  let legal := fun (p : Nat × Submission Nat Nat) =>
    p.1 == p.2.sender && p.2.round == 0 && p.2.choice ≤ p.1
  let expected := if legal x && legal y &&
      ((x.1 == 1 && y.1 == 2) || (x.1 == 2 && y.1 == 1)) then
    some (if x.1 == 2 then [x.2.choice,y.2.choice] else [y.2.choice,x.2.choice])
    else none
  (game.advance start [x,y]).map Snapshot.state == expected &&
    game.advance start [x,y] == game.advance start [y,x]

end GamelibTest.Session
