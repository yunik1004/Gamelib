import Gamelib.Space.Itinerary

namespace GamelibTest.Itinerary
open Gamelib

private def graph : Network Nat := ⟨fun n => [n+1,n+2]⟩
private def stages (n : Nat) := (List.range n).map fun i =>
  Network.Stage.mk (2*i+2) [[2*i+2],[2*i+1,2*i+2]]
#guard graph.itinerary? 0 (stages 10000) == some 20000
#guard graph.itinerary? 7 [] == some 7
#guard graph.itinerary? 7 [⟨7,[[]]⟩] == some 7
#guard graph.itinerary? 0 [⟨1,[]⟩] == none
#guard graph.itinerary? 0 [⟨1,[[1],[2]]⟩] == none
#guard graph.itinerary? 0 [⟨1,[[1]]⟩,⟨4,[[2,4],[4]]⟩] == none

end GamelibTest.Itinerary
