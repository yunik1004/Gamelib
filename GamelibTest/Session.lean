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

end GamelibTest.Session
