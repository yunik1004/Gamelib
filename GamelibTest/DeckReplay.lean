import Gamelib.Core.Deck.Replay

namespace GamelibTest.DeckReplay
open Gamelib

private def sample := [true,false,true,false]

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
  let result := Deck.dealChecked xs tickets
  if result.toOption != actual then return false
  match result with
  | .error failure => if bad != some failure then return false
  | .ok _ => if bad.isSome then return false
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

-- Check requests against inventory independently of the order of the cards.
private def sequences (maxSize : Nat) :=
  (List.range (maxSize+1)).flatMap fun n =>
    (List.range (2^n)).map fun bits => (List.range n).map bits.testBit

private def checkOrder (xs wanted : List Bool) : Bool :=
  let enough := wanted.count true ≤ xs.count true && wanted.count false ≤ xs.count false
  match Deck.ticketsFor xs wanted with
  | none => !enough
  | some ts => enough && (Deck.deal xs ts).any fun d => d.drawn == wanted

example : ((sequences 5).all fun xs => (sequences 6).all (checkOrder xs)) = true := by
  native_decide

-- Repeatedly taking the front card should not scan the entire remaining deck.
private def longReplay (n : Nat) : Bool := Id.run do
  let xs := List.range n
  let ts := List.replicate n 0
  let some result := Deck.deal xs ts | return false
  let some codes := Deck.ticketsFor xs xs | return false
  let invalid := ts ++ [0]
  let .error failure := Deck.dealChecked xs invalid | return false
  return result.remaining.isEmpty && result.drawn == xs && codes == ts &&
    failure == (n,0) && Deck.firstInvalid n invalid == some failure

#guard longReplay 100000

-- Cross the list traversal budget, then check an invalid ticket and an
-- untouched suffix after several indexed removals.
#guard checkReplay 11 [9,8,6,1,2,4,0]
#guard checkReplay 11 [9,8,6,1,2,4,5,0]
#guard checkReplay 11 [0,0,0,7,6,5,4,3,2,1,0]
#guard checkReplay 11 [0,0,0,7,6,5,4,3,2,1,0,0]

private def longBackReplay (n : Nat) : Bool :=
  let xs := List.range n
  let ts := xs.reverse
  (Deck.deal xs ts).any fun result => result.remaining.isEmpty && result.drawn == ts

#guard longBackReplay 100000

end GamelibTest.DeckReplay
