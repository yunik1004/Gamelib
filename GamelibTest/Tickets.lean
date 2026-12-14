import Gamelib.Core.Tickets

namespace GamelibTest.Tickets
open Gamelib

private def chest : Distribution String :=
  ⟨[("map",0),("coin",3),("map",2),("coin",1),("map",1)],by decide⟩

#guard chest.draw? 0 == some "coin"
#guard chest.draw? 6 == some "map"
#guard chest.draw? 7 == none
#guard chest.ticketFor (· == "map") == some 3
#guard chest.ticketFor (· == "map") 1 == some 4
#guard chest.ticketFor (· == "map") 2 == some 6
#guard chest.ticketFor (· == "map") 3 == none
#guard chest.ticketFor (· == "key") == none
#guard chest.ticketsBefore (· == "map") 100 == 3

private def huge : Distribution Bool := ⟨[(true,0),(false,10^80),(true,10^70)],by decide⟩
#guard huge.ticketFor id (10^70-1) == some (10^80+10^70-1)
#guard huge.draw? (10^80+10^70) == none
#guard huge.ticketFor id (10^70) == none

-- Expand only these small tables to compare every ticket and rank independently.
private def check (a b c d mask : Nat) : Bool :=
  let entries := [(0,a),(1,b),(0,c),(2,d)]
  if h : 0 < (entries.map Prod.snd).sum then
    let table : Distribution Nat := ⟨entries,h⟩
    let matchesEvent := fun k => mask.testBit k
    let expanded := entries.flatMap fun (k,w) => List.replicate w k
    let indices := (List.range expanded.length).filter fun t => expanded[t]?.any matchesEvent
    table.matchingTickets matchesEvent == indices.length &&
      table.probability matchesEvent == (indices.length : Rat) / expanded.length &&
      (List.range (expanded.length+2)).all fun t =>
        table.draw? t == expanded[t]? &&
        table.ticketFor matchesEvent t == indices[t]? &&
        table.ticketsBefore matchesEvent t == (indices.filter (· < t)).length
  else true

example : (let w := List.range 4
    w.all fun a => w.all fun b => w.all fun c => w.all fun d =>
      (List.range 8).all (check a b c d)) = true := by native_decide

end GamelibTest.Tickets
