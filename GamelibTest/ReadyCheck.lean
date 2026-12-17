import Gamelib.Simulation.ReadyCheck

namespace GamelibTest.ReadyCheck
open Gamelib

private def online (_ : Nat) := true
private def start : ReadyCheck Nat := {players := [2,0,1]}
private def allReady := {start with ready := [0,1,2]}
private def noPlayers : ReadyCheck Nat := {players := []}
private def repeated : ReadyCheck Nat := {players := [2,0,2],ready := [0,2]}

#guard (noPlayers.submit 0 ⟨0,0,true⟩).isNone
#guard (noPlayers.advance online).isNone
#guard (repeated.submit 2 ⟨2,0,false⟩).isNone
#guard (repeated.advance online).isNone
#guard (start.submit 1 ⟨0,0,true⟩).isNone
#guard (start.submit 3 ⟨3,0,true⟩).isNone
#guard (start.submit 2 ⟨2,1,true⟩).isNone
#guard start.submit 1 ⟨1,0,false⟩ == some start
#guard ({start with ready := [2]}).submit 0 ⟨0,0,true⟩ == some {start with ready := [0,2]}
#guard (allReady.submit 1 ⟨1,0,false⟩ |>.bind fun lobby => lobby.advance online).isNone
#guard allReady.submit 1 ⟨1,0,true⟩ == some allReady
#guard allReady.submit 1 ⟨1,0,false⟩ == some {start with ready := [0,2]}
#guard ({start with ready := [1,1,0]}).submit 1 ⟨1,0,false⟩ == some {start with ready := [0]}

#guard start.missing online == [2,0,1]
#guard ({start with ready := [2,3]}).missing (· != 2) == [2,0,1]
#guard allReady.missing (· == 0) == [2,1]
#guard (allReady.advance (· != 1)).isNone
#guard allReady.advance online == some {start with round := 1}

private def complete (lobby : ReadyCheck Nat) (order : List Nat) : Option (ReadyCheck Nat) := do
  let result ← order.foldlM (fun state p => state.submit p ⟨p,lobby.round,true⟩) lobby
  result.advance online

private def second := complete start [2,1,0,2]
#guard second == some {start with round := 1}
#guard (second.bind fun lobby => lobby.advance online).isNone
#guard (second.bind fun lobby => lobby.submit 0 ⟨0,0,true⟩).isNone
#guard (second.bind fun lobby => complete lobby [0,1,2]) == some {start with round := 2}

-- Compare every readiness and connection mask against a per-player truth table.
private def compare (ready connected : Nat) :=
  let lobby := {start with round := 1,ready := [1,2,0].filter ready.testBit}
  let absent (p : Nat) := !(ready.testBit p && connected.testBit p)
  let expected := start.players.filter absent
  lobby.missing connected.testBit == expected &&
    lobby.advance connected.testBit == (if expected.isEmpty then some {start with round := 2} else none) &&
    (List.range 4).all fun auth => (List.range 4).all fun sender =>
      (List.range 3).all fun turn => [true,false].all fun choice =>
        let allowed := auth == sender && sender < 3 && turn == 1
        let vote : Submission Nat Bool := ⟨sender,turn,choice⟩
        match lobby.submit auth vote with
        | none => !allowed
        | some updated =>
          let missing := start.players.filter fun p =>
            !(connected.testBit p && if p == sender then choice else ready.testBit p)
          allowed && updated.players == start.players && updated.round == 1 &&
            updated.missing connected.testBit == missing && updated.submit auth vote == some updated &&
            start.players.all fun p =>
              updated.ready.contains p == (if p == sender then choice else ready.testBit p)

#guard (List.range 8).all fun ready => (List.range 8).all (compare ready)

example {P : Type} [DecidableEq P] {a b : ReadyCheck P} {available : P → Bool}
    (step : a.advance available = some b) (p : P) (choice : Bool) :
    b.submit p ⟨p,a.round,choice⟩ = none := by
  obtain ⟨_,_,rfl⟩ := (a.advance_eq_some_iff available b).mp step
  simp [ReadyCheck.submit]

end GamelibTest.ReadyCheck
