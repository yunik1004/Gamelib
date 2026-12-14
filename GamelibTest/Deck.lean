import Gamelib.Core.Deck

namespace GamelibTest.Deck
open Gamelib

private def sample := [true,false,true,false]
#guard Deck.hands sample 2 ==
  [[true,false],[false,false],[false,true],[true,false],[true,true],[true,false]]
#guard Deck.weights id sample 2 == [(0,1),(1,4),(2,1)]
#guard (Deck.draw id sample 2).map (·.probability (· ≥ 1)) == some (5/6)
#guard (Deck.draw id [] 0).map (·.entries) == some [(0,1)]
#guard (Deck.draw id [] 1).isNone
#guard (Deck.draw id sample 5).isNone
#guard (Deck.draw id sample 4).map (·.probability (· == 2)) == some 1
#guard (Deck.draw id [true,true,true] 2).map (·.entries) == some [(0,0),(1,0),(2,3)]
#guard (Deck.draw id [false,false] 1).map (·.probability (· > 0)) == some 0

#guard Deck.probabilityAt id sample 2 1 == some (2/3)
#guard Deck.probabilityAt id sample 2 3 == some 0
#guard Deck.probabilityAt id sample 5 0 == none
#guard Deck.probabilityAt id [] 0 0 == some 1
#guard Deck.binomial 4 1000000000 == 0
#guard Deck.binomial 1000000000 999999999 == 1000000000
#guard Deck.weights id sample 5 == [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)]

-- Leaving two cards behind gives three possible match counts.
#guard
  let deck := List.replicate 10000 true ++ List.replicate 10000 false
  let weights := Deck.weights id deck 19998
  Deck.probabilityAt id deck 19998 9999 == some (10000/19999) &&
  weights.length == 19999 &&
    weights.filter (·.2 > 0) == [(9998,49995000),(9999,100000000),(10000,49995000)]

-- A hand of five from a 52-card deck with four marked positions.
private def marked := List.replicate 4 true ++ List.replicate 48 false
#guard Deck.weights id marked 5 ==
  [(0,1712304),(1,778320),(2,103776),(3,4512),(4,48),(5,0)]
#guard (Deck.draw id marked 5).map (·.expectation (fun n => n)) == some (5/13)
#guard (Deck.draw id marked 5).map (·.probability (· ≥ 1)) == some (1 - 1712304/2598960)

-- Independent enumeration by bit masks, one bit per physical card.
private def compare (size marks : Nat) :=
  let positions := List.range size
  let cards := positions.map marks.testBit
  let outcomes := (List.range (2^size)).map fun mask =>
    let chosen := positions.filter mask.testBit
    (chosen.length,chosen.countP marks.testBit)
  (List.range (size+1)).all fun n =>
    (List.range (n+2)).all (fun k =>
      Deck.probabilityAt id cards n k ==
        some ((outcomes.count (n,k) : Rat) / outcomes.countP (·.1 == n))) &&
    Deck.weights id cards n ==
      (List.range (n+1)).map (fun k => (k,outcomes.count (n,k)))

#guard (List.range 8).all fun size => (List.range (2^size)).all (compare size)

#guard Deck.binomial 100 50 == 100891344545564193334812497256
#guard Deck.ways id (List.replicate 100 true) 50 50 == Deck.binomial 100 50
#guard Deck.ways id sample 2 3 == 0
#guard Deck.ways id sample 5 1 == 0

-- The number of hands here exceeds 10^28.
#guard match Deck.draw id (List.replicate 50 true ++ List.replicate 50 false) 50 with
  | some d => d.entries.length == 51 && d.expectation (fun k => k) == 25 &&
      d.probability (· == 50) == 1/100891344545564193334812497256
  | none => false

#guard Deck.deal sample [2,0] == some ⟨[true,true],[false,false]⟩
#guard Deck.deal sample.zipIdx [2,0] ==
  some ⟨[(true,2),(true,0)],[(false,1),(false,3)]⟩
#guard Deck.ticketsFor sample [true,true] == some [0,1]
#guard Deck.ticketsFor sample [true,true,true] == none
#guard Deck.ticketsFor (List.range 4) [2,0] == some [2,0]
#guard Deck.ticketsFor (List.range 4) [2,2] == none
#guard Deck.deal sample [3,2,1,0] == some ⟨sample.reverse,[]⟩
#guard Deck.deal sample [0,3,5] == none
#guard Deck.firstInvalid 4 [0,3,5] == some (1,3)
#guard Deck.firstInvalid 4 [3,2,1,0,0] == some (4,0)

private def logs : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (logs n).flatMap fun tail => (List.range 5).map (· :: tail)

private def checkReplay (size : Nat) (tickets : List Nat) : Bool := Id.run do
  let xs := List.range size
  let actual := Deck.deal xs tickets
  let bad := Deck.firstInvalid size tickets
  let mut deck := xs
  let mut drawn := #[]
  for t in tickets do
    let some card := deck[t]? | return actual.isNone && bad == some (drawn.size,t)
    deck := deck.take t ++ deck.drop (t+1)
    drawn := drawn.push card
  return actual == some ⟨drawn.toList,deck⟩ && bad.isNone &&
    Deck.ticketsFor xs drawn.toList == some tickets

#guard (List.range 6).all fun n =>
  (logs n).all fun ts => (List.range 5).all fun size => checkReplay size ts

end GamelibTest.Deck
