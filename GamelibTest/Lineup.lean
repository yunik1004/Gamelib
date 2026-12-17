import Gamelib.Core.Lineup

namespace GamelibTest.Lineup
open Gamelib.Lineup

#guard count (A := Nat) [] == 1
#guard draw (A := Nat) [] 0 == some []
#guard draw (A := Nat) [] 1 == none
#guard count [[1],[],[2]] == 0
#guard draw [[1],[],[2]] 0 == none
#guard ticketFor [[1],[],[2]] [] == none
#guard draw [[7,7],[7]] 0 == some [⟨0,0,7⟩,⟨1,0,7⟩]
#guard draw [[7,7],[7]] 1 == some [⟨0,1,7⟩,⟨1,0,7⟩]
#guard ticketFor [[7,7],[7]] [⟨1,0,7⟩,⟨0,1,7⟩] == some 3
#guard ticketFor [[7,7],[7]] [⟨0,0,7⟩,⟨0,1,7⟩] == none
#guard ticketFor [[7,7],[7]] [⟨0,0,7⟩,⟨1,1,7⟩] == none
#guard ticketFor [[7,7],[7]] [⟨1,0,7⟩,⟨0,1,8⟩] == none

private def cards := [[0,1,2],[3,4,5],[6,7,8],[9,10,11]]
#guard count cards == 1944
#guard draw cards 1944 == none
#guard (List.range 1944).all fun t => (draw cards t).bind (ticketFor cards) == some t

-- Slot lookup must still reject an invalid suffix after finding the requested pick.
#guard pickAt? [[7,7],[7]] 0 1 == some ⟨0,1,7⟩
#guard pickAt? [[1],[2],[]] 0 0 == none
#guard pickAt? [[1],[2],[3]] 0 6 == none
#guard pickAt? [[1],[2],[3]] 3 0 == none
#guard pickAt? (A := Nat) [] 0 0 == none
#guard drawFrom [[7,7],[7]] 9 1 == some [⟨9,1,7⟩,⟨10,0,7⟩]

private def checkSlots (groups : List (List Nat)) :=
  (List.range (count groups + 2)).all fun ticket =>
    let picks := draw groups ticket
    (List.range (groups.length + 2)).all fun slot =>
      let expected := picks.bind (fun xs => xs[slot]?)
      pickAt? groups slot ticket == expected &&
        matchesSlot (· % 2 == 0) groups slot ticket == expected.any (fun p => p.value % 2 == 0)

#guard checkSlots cards
#guard checkSlots [[1],[2,2,3],[0,1]]
#guard checkSlots [[1],[],[2]]
#guard checkSlots []
#guard pickAt? (List.replicate 10000 [7]) 9999 0 == some ⟨9999,0,7⟩
#guard pickAt? (List.replicate 10000 [7] ++ [[]]) 0 0 == none

-- The first ticket visits the groups in order, even in a long recording.
#guard let groups := List.replicate 2048 [0]
  (draw groups 0).bind (ticketFor groups) == some 0

private def weeks := [2,4,6,9]
#guard (List.range 1944).all fun t =>
  (schedule cards weeks t).bind (ticketForSchedule cards weeks) == some t
#guard scheduleIssue cards weeks 1943 == none
#guard scheduleIssue cards weeks 1944 == some (.invalidTicket 1944 1944)
#guard scheduleIssue cards [2,4,6] 0 == some (.slotCount 4 3)
#guard scheduleIssue cards [2,4,6,9,11] 0 == some (.slotCount 4 5)
#guard scheduleIssue cards [2,4,4,2] 0 == some (.duplicate 2)
#guard scheduleIssue [[1],[],[]] ["a","b","c"] 0 == some (.emptyGroup 1)
#guard scheduleIssue [[1],[],[]] ["a","b","a"] 0 == some (.duplicate "a")
#guard schedule cards [2,4,6] 0 == none
#guard schedule cards [2,4,6,9,11] 0 == none
#guard schedule cards [2,4,4,9] 0 == none
#guard schedule (A := Nat) (K := Nat) [] [] 0 == some []
#guard ticketForSchedule [[7],[7]] ["a","b"] [("b",⟨0,0,7⟩),("a",⟨1,0,7⟩)] == none
#guard ticketForSchedule [[7],[7]] ["a","a"] [("a",⟨0,0,7⟩),("a",⟨1,0,7⟩)] == none
#guard ticketForSchedule [[7],[7]] ["a","b"] [("a",⟨1,0,7⟩),("b",⟨0,0,7⟩)] == some 1

private def balanced :=
  let all := (List.range 1944).filterMap (draw cards)
  (List.range 4).all fun slot => (List.range 12).all fun card =>
    all.countP (fun xs => (xs[slot]?.map Pick.value) == some card) == 162
#guard balanced

private def varied := [[5],[6,7],[8,9,10]]
#guard count varied == 36
#guard (List.range 36).all fun t => (draw varied t).bind (ticketFor varied) == some t

-- The last ticket can be replayed without enumerating earlier outcomes.
private def large := List.replicate 40 [0,1,2]
#guard (draw large (count large - 1)).bind (ticketFor large) == some (count large - 1)

#guard slotCount (· == 7) cards == 162
#guard slotProbability (· == 7) cards 2 == some (1/12)
#guard slotProbability (· == 12) cards 0 == some 0
#guard slotProbability (· == 7) cards 4 == none
#guard slotProbability id [] 0 == none
#guard slotProbability id [[true],[]] 0 == none
#guard slotProbability (· == 7) [[7,7,0],[7]] 0 == some (5/6)
#guard slotProbability (· == 2) large 39 == some (1/3)

private def compareSlots (groups : List (List Nat)) (mask : Nat) :=
  let tickets := List.range (count groups)
  let matchCard := fun x : Nat => mask.testBit (x-5)
  (List.range groups.length).all fun slot =>
    let hits := tickets.countP fun t =>
      ((draw groups t).bind fun xs => xs[slot]?).any (fun p => matchCard p.value)
    slotProbability matchCard groups slot == some ((hits : Rat) / tickets.length)

#guard (List.range 64).all (compareSlots varied)
#guard (List.range 64).all (compareSlots varied.reverse)

private def weather := [["rain","fog","rain"],["rain"]]
#guard pairCount (· == "rain") (· == "fog") weather == 1
#guard jointProbability (· == "rain") (· == "fog") weather 0 1 == some (1/6)
#guard jointProbability (· == "rain") (· == "fog") weather 0 0 == some 0
#guard jointProbability (· == "rain") (· == "rain") weather 0 0 == some (5/6)
#guard jointProbability (· == "snow") (· == "rain") weather 0 1 == some 0
#guard jointProbability id id [[true],[]] 0 1 == none
#guard jointProbability id id [[true]] 1 1 == none
#guard jointProbability id id [[true]] 0 1 == none
#guard jointProbability id id [] 0 0 == none
#guard jointProbability (· == 0) (· == 1) large 39 2 == some (1/9)
#guard conditionalProbability (· == "rain") (· == "fog") weather 0 1 == some (1/5)
#guard conditionalProbability (· == "fog") (· == "rain") weather 1 0 == some 1
#guard conditionalProbability (· == "fog") (· == "fog") weather 1 0 == some 0
#guard conditionalProbability (· == "snow") (· == "rain") weather 0 1 == none
#guard conditionalProbability (· == "rain") (· == "rain") weather 2 0 == none
#guard conditionalProbability (· == "rain") (· == "rain") weather 0 2 == none
#guard conditionalProbability id id [[true],[]] 0 1 == none
#guard conditionalProbability id id [] 0 0 == none
#guard conditionalProbability (· > 0) (· == 2) [[0,1,2]] 0 0 == some (1/2)
#guard conditionalProbability (· == 0) (· == 1) large 39 2 == some (1/3)

private def comparePairs :=
  let groups := [[0,1,1],[2],[0,2]]
  let draws := (List.range (count groups)).filterMap (draw groups)
  (List.range 3).all fun a => (List.range 3).all fun b =>
    (List.range 8).all fun m =>
      let evidence := draws.filter fun xs => xs[a]?.any (fun p => m.testBit p.value)
      (List.range 8).all fun n =>
        let hits := evidence.countP fun xs => xs[b]?.any (fun p => n.testBit p.value)
        let odds := if evidence.isEmpty then none else some ((hits : Rat) / evidence.length)
        jointProbability m.testBit n.testBit groups a b == some ((hits : Rat) / draws.length) &&
          conditionalProbability m.testBit n.testBit groups a b == odds
#guard comparePairs

end GamelibTest.Lineup
