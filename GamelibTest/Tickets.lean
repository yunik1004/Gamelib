import Gamelib.Core.Tickets

namespace GamelibTest.Tickets
open Gamelib

private def chest : Distribution String :=
  ⟨[("map",0),("coin",3),("map",2),("coin",1),("map",1)],by decide⟩

#guard Distribution.countTickets ([] : List (Bool × Nat)) id == 0
#guard Distribution.countTickets [(true,0),(false,0)] id == 0
#guard Distribution.countTickets chest.entries (· == "map") == 3
#guard Distribution.countTickets chest.entries (· != "map") == 4
#guard Distribution.drawFrom? ([] : List (Bool × Nat)) 0 == none
#guard Distribution.drawFrom? [(true,0),(false,0)] 0 == none
#guard Distribution.drawFrom? chest.entries 0 == some "coin"
#guard Distribution.drawFrom? chest.entries 7 == none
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

private def padded (n : Nat) : Distribution Bool :=
  ⟨List.replicate n (false,1) ++ [(true,0),(false,2),(true,3),(true,0)],by simp⟩

private def checkLongTable : Bool :=
  let longTable := padded 99996
  let starts := longTable.ticketStarts
  starts.length == 99998 && starts.head? == some (0,false) &&
    starts.drop 99996 == [(99996,false),(99998,true)] &&
    longTable.draw? 0 == some false && longTable.draw? 99997 == some false &&
    longTable.draw? 100000 == some true && longTable.draw? 100001 == none &&
    Distribution.drawFrom? longTable.entries 99998 == some true &&
    longTable.ticketsBefore id 0 == 0 && longTable.ticketsBefore id 99998 == 0 &&
    longTable.ticketsBefore id 100000 == 2 && longTable.ticketsBefore id 100002 == 3 &&
    longTable.ticketsBefore (!·) 100001 == 99998 && longTable.ticketFor id 2 == some 100000

#guard checkLongTable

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

private def splitHuge : Distribution Bool :=
  ⟨[(false,10^80-1),(true,0),(false,1),(true,10^70),(false,0)],by decide +kernel⟩
private def shorter : Distribution Bool :=
  ⟨[(false,10^80),(true,10^70-1)],by decide +kernel⟩

#guard huge.firstTicketChange splitHuge == none
#guard huge.firstReplayFailure shorter == some (10^80+10^70-1)
#guard shorter.firstReplayFailure huge == none
#guard shorter.firstTicketChange huge == some (10^80+10^70-1)
#guard huge.firstTicketWhere shorter (fun a b => a.isNone && b.isNone) == some (10^80+10^70)
#guard huge.firstTicketWhere chest (fun a b => a == some false && b == some "map") == some 3

private def samples : List (Distribution Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c => (List.range 3).filterMap fun d =>
      if h : 0 < a+b+c+d then some ⟨[(0,a),(1,b),(0,c),(2,d)],by simp; omega⟩ else none

private def compareExpanded (x y : Distribution Nat) : Bool :=
  let expand := fun (d : Distribution Nat) => d.entries.flatMap fun (k,w) => List.replicate w k
  let xs := expand x
  let ys := expand y
  let tickets := List.range (max xs.length ys.length + 1)
  x.firstTicketChange y == tickets.find? (fun t => xs[t]? != ys[t]?) &&
    x.firstReplayFailure y == tickets.find? (fun t => xs[t]?.isSome && xs[t]? != ys[t]?) &&
    x.firstTicketWhere y (fun a b => a == some 1 && b == some 0) ==
      tickets.find? (fun t => xs[t]? == some 1 && ys[t]? == some 0)

#guard samples.length == 80
#guard samples.all fun x => samples.all (compareExpanded x)

end GamelibTest.Tickets
