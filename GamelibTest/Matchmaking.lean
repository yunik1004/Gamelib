import Gamelib.Simulation.Matchmaking

namespace GamelibTest.Matchmaking
open Gamelib Gamelib.Matchmaking

private def m : Matchmaking := ⟨10,5,30,80⟩
private def a : Ticket Nat := ⟨0,100,0,80⟩
private def b : Ticket Nat := ⟨1,120,2,79⟩
private def c : Ticket Nat := ⟨2,80,2,80⟩

#guard !m.eligible 3 a b
#guard m.eligible 4 a b && m.eligible 4 b a
#guard !m.eligible 4 {a with ping := 81} b
#guard !m.eligible 4 a {b with ping := 81}
#guard !m.eligible 4 a {b with player := a.player}
#guard !m.eligible 1 a {b with rating := 100}
#guard m.eligible 2 a {b with rating := 90}
#guard m.eligible 6 a {b with rating := 130}
#guard !m.eligible (10^30) a {b with rating := 131}
#guard !({m with growth := 0}).eligible 100 a b
#guard ({m with maxGap := 5}).tolerance 0 0 == 5
#guard m.choose 4 a [] == none
#guard m.choose 3 a [a,b,c] == none
#guard m.choose 4 a [a,b,c] == some b
#guard m.choose 4 a [c,b] == some c
#guard
  let closer := {b with rating := 105}
  m.choose 4 a [b,{c with rating := 100, ping := 81},closer] == some closer

end GamelibTest.Matchmaking
