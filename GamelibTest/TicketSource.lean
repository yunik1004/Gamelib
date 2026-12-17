import Gamelib.Core.Tickets.Replay
import Gamelib.Core.TicketSource

namespace GamelibTest.TicketSource
open Gamelib

private def cycle : TicketSource Nat 8 where
  next n := (⟨n % 8,by omega⟩,n+2)

private def old : Distribution String := ⟨[("coin",1),("gem",1)],by decide⟩
private def patch : Distribution String := ⟨[("coin",1),("gem",2)],by decide⟩
private def bonus : Distribution String := ⟨[("key",2),("map",2)],by decide⟩
private def large : Distribution String := ⟨[("coin",9)],by decide⟩

#guard old.firstReplayFailure patch == none
#guard cycle.run 2 6 [old,bonus] ==
  ⟨[⟨"coin",0,1⟩,⟨"key",0,1⟩],10,.complete⟩
#guard cycle.run 2 6 [patch,bonus] ==
  ⟨[⟨"coin",0,2⟩,⟨"map",2,1⟩],12,.complete⟩
#guard (cycle.run 2 6 [old,bonus]).firstDifference (cycle.run 2 6 [patch,bonus]) == some 0
#guard (cycle.run 2 6 [old,bonus]).firstDifference (cycle.run 3 6 [old,bonus]) == none
#guard (cycle.run 2 6 [old]).firstDifference (cycle.run 2 6 [old,large]) == some 1
#guard (cycle.run 2 6 [old]).firstDifference (cycle.run 2 6 [old,bonus]) == some 1
#guard cycle.run 0 6 [old] == ⟨[],6,.exhausted 0⟩
#guard cycle.run 1 4 [old,patch,bonus] == ⟨[⟨"coin",0,1⟩],8,.exhausted 1⟩
#guard cycle.run 0 6 [large] == ⟨[],6,.tooLarge 9⟩
#guard cycle.run 1 4 [old,large] == ⟨[⟨"coin",0,1⟩],6,.tooLarge 9⟩
#guard cycle.sample 3 6 1 == ⟨none,8,1⟩
#guard cycle.sample 3 8 1 == ⟨some 0,10,1⟩
#guard cycle.sample 3 6 2 == ⟨some 0,10,2⟩
#guard cycle.sample 0 6 2 == ⟨none,10,2⟩

-- Count the preimages of every ticket, including when no full block fits.
private def balanced (size bound : Nat) : Bool :=
  let tickets := (List.finRange size).filterMap (TicketSource.decode bound)
  tickets.length == size / bound * bound &&
    (List.finRange bound).all fun t => tickets.count t == size / bound

#guard (List.range 33).all fun n => (List.range 34).all (balanced n)

-- Check search against an explicit stream and the incomplete block's start.
private def check (seed bound fuel : Nat) : Bool :=
  let r := cycle.sample bound seed fuel
  let cutoff := 8 - 8 % bound
  let hit := (List.range fuel).find? fun i => (seed+2*i)%8 < cutoff
  let used := hit.elim fuel (· + 1)
  r.used == used && r.state == seed+2*used &&
    r.ticket.map Fin.val == hit.map (fun i => (seed+2*i)%8 % bound)

#guard (List.range 8).all fun s => (List.range 11).all fun b =>
  (List.range 13).all (check s b)

private def stuck : TicketSource Nat 8 where
  next n := (7,n+1)

#guard stuck.run 100000 0 [patch] == ⟨[],100000,.exhausted 100000⟩

private def longComparison (n : Nat) : Bool :=
  let draws := (List.range n).map fun i => TicketSource.Row.mk i i 1
  let a : TicketSource.Trace Unit Nat := ⟨draws,(),.complete⟩
  let b : TicketSource.Trace Bool Nat := ⟨draws,true,.exhausted 2⟩
  a.firstDifference a == none && a.firstDifference b == some n &&
    a.firstDifference {b with rows := draws.dropLast} == some (n-1)

#guard longComparison 100000

-- Every draw consumes one word. A late rejection consumes one more and stops the run.
private def longRun (n : Nat) : Bool :=
  let tables : List (Distribution Nat) := (List.range n).map fun i => ⟨[(i,1)],by simp⟩
  let rows := (List.range n).map fun i => TicketSource.Row.mk i 0 1
  let complete := stuck.run 1 0 tables
  let failed := stuck.run 1 0 (tables ++ [⟨[(n,3)],by simp⟩,⟨[(n+1,1)],by simp⟩])
  complete == ⟨rows,n,.complete⟩ && failed == ⟨rows,n+1,.exhausted 1⟩ &&
    complete.consumed == n && failed.consumed == n+1

#guard longRun 100000

-- A single draw can scan as many rows as a long run has tables.
private def sparse (n : Nat) : Distribution String :=
  ⟨List.replicate n ("skip",0) ++ [("key",1)], by simp⟩

#guard (sparse 100000).draw ⟨0,(sparse 100000).positive⟩ == "key"
#guard stuck.run 1 0 [sparse 100000] == ⟨[⟨"key",0,1⟩],1,.complete⟩
#guard stuck.run 0 0 [sparse 100000] == ⟨[],0,.exhausted 0⟩

end GamelibTest.TicketSource
