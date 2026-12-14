import Gamelib.Verification.Cover

namespace GamelibTest.Cover
open Gamelib Motion

private def board : List Point := [(0,0),(1,0),(0,1),(1,1)]
private def choices := Gamelib.Cover.placements board board [.identity,.left,.half,.right]
  [(0,0),(1,0)]
#guard choices.length == 4
#guard (Gamelib.Cover.solve (fun _ => choices) board [0,1]).length == 4
#guard (Gamelib.Cover.solve (fun _ => choices) board [0]).isEmpty
#guard (Gamelib.Cover.solve (fun _ : Nat => [[0],[0]]) [0] [0]) == [[[0]]]
#guard (Gamelib.Cover.solve (fun _ : Nat => [[]]) ([] : List Nat) [0]).isEmpty
#guard (Gamelib.Cover.solve (fun _ : Nat => []) ([] : List Nat) []) == [[]]
#guard !Gamelib.Cover.exactFit [0,1,2] [[0,1],[1,2]]
#guard !Gamelib.Cover.exactFit [0,1,2] [[0],[2]]
#guard !Gamelib.Cover.exactFit [0,0] [[0],[0]]
#guard !Gamelib.Cover.exactFit [0] [[0,1]]
#guard Gamelib.Cover.exactFit [0,1,2] [[2],[1,0]]
#guard (Gamelib.Cover.placements board board [.identity] [(0,0),(0,0)]).isEmpty

end GamelibTest.Cover
