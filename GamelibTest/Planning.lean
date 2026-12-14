import Gamelib.AI.Planning
import Gamelib.Verification.Search

namespace GamelibTest.Planning
open Gamelib

private def line : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s d => if s+d ≤ 10000 then some ⟨s+d,[]⟩ else none⟩
private def move : Behavior Nat Nat :=
  Behavior.utility [2,1,3] fun _ d => if d == 3 then none else some (-2)
private def tree := Behavior.selector [
  Behavior.sequence [Behavior.condition (· == 0),move],fun _ => .running 1]
#guard tree 0 == .running 2 && tree 1 == .running 1
#guard Behavior.shadowed [move,tree] [0,1] == [1]
#guard line.invalidActions tree [0,1,9999,10000] == [(10000,1)]
#guard line.plan [1,2] 3 2 == some [1,2]
#guard line.routeTo [1,2] 2 (· ≥ 5) == none
#guard line.routeTo [] 0 (· == 0) == some []
#guard !(line.explore [1] 0).complete
#guard (line.explore [0,1,1] 10000).complete
#guard (line.explore [0,1,1] 10000).paths.size == 10001
#guard (line.explore [1] 3).violations ⟨"bound",(· < 3)⟩ == [(3,[1,1,1])]

private def graph (mask : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if mask.testBit (3*s+a) then some ⟨a,[]⟩ else none⟩
#guard (List.range 512).all fun mask =>
  let m := graph mask
  let actions := [0,1,2]
  let reached := m.explore actions 2
  reached.complete && actions.all fun g =>
    let path := (m.counterexample actions 2 (fun t => t.outcome.state != g)).map Trace.actions
    reached.route g == path && m.plan actions g 2 == path

end GamelibTest.Planning
