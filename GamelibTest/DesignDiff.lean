import Gamelib.Verification.DesignDiff

open Gamelib.DesignDoc
namespace GamelibTest.DesignDiff

private def node (k : Nat) (uses : List Nat) : Row Nat :=
  {key := k, label := "Entry", content := .asset "A", uses}
private def graph := [node 1 [2],node 2 [1],node 3 [1,2],node 4 [3],node 5 []]
#guard impact graph [2,2] == [(2,0),(1,1),(3,1),(4,2)]
#guard broken [node 1 [0],node 1 []] == [.missing 1 0,.duplicate 1]
#guard (diff graph graph.reverse).toOption == some ⟨[],[]⟩
#guard (diff graph [node 1 [7]]).toOption.isNone
#guard (diff graph [node 2 [],node 3 [2],node 4 [3],node 5 [],node 6 []]).toOption.any
  fun c => c.edits.map (·.key) == [1,2,3,6] && c.affected == [(1,0),(2,0),(3,0),(6,0),(4,1)]
#guard (diff [node 1 []] [{node 1 [] with revision := "new"}]).toOption.any
  fun c => c.affected == [(1,0)]
private def cost (x : Rat) (unit : String) : Row Nat :=
  {key := 1, label := "Cost", content := .parameter x unit}
#guard (Edit.mk 1 (some (cost 5 "gold")) (some (cost 3 "gold"))).delta == some (-2)
#guard (Edit.mk 1 (some (cost 5 "gold")) (some (cost 3 "gems"))).delta == none
#guard (impact ((List.range 10000).map fun k => node (k+1) [k]) [0]).getLast? ==
  some (10000,10000)
end GamelibTest.DesignDiff
