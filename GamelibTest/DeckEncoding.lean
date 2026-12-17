import Gamelib.Core.Deck.Encoding

namespace GamelibTest.DeckEncoding
open Gamelib.Deck

#guard ticketsForIndexed ([] : List Nat) [] == some []
#guard ticketsForIndexed [3,1,3,2] [3,3,1] == some [0,1,0]
#guard ticketsForIndexed [3,1,3,2] [3,3,3] == none
#guard ticketsForIndexed [1,2] [4] == none

private structure Card where
  id : Nat
  deriving DecidableEq

private instance : Hashable Card where
  hash _ := 0

#guard ticketsForIndexed ([⟨1⟩,⟨2⟩,⟨1⟩] : List Card) [⟨2⟩,⟨1⟩] == some [1,0]
#guard ticketsForIndexed ([⟨1⟩,⟨2⟩] : List Card) [⟨2⟩,⟨2⟩] == none

private def wordsUpTo : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: (wordsUpTo n).flatMap fun xs => [false :: xs, true :: xs]

#guard (wordsUpTo 5).all fun xs => (wordsUpTo 6).all fun wanted =>
  ticketsForIndexed xs wanted == ticketsFor xs wanted

#guard let xs := List.range 100000
       ticketsForIndexed xs xs.reverse == some xs.reverse

end GamelibTest.DeckEncoding
