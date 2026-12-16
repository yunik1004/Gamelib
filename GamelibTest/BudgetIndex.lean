import Gamelib.Verification.Tradeoffs

namespace GamelibTest.BudgetIndex
open Gamelib

private def plans : List (Tradeoff Nat) :=
  [⟨4,10,[1]⟩,⟨4,3,[2]⟩,⟨4,3,[3]⟩,⟨5,6,[4]⟩,⟨2,10^60,[5]⟩]
private def index := Tradeoff.index plans

#guard index.minimum == some 3
#guard index.lookup 2 == none
#guard index.lookup 3 == some ⟨4,3,[2]⟩
#guard index.lookup 9 == some ⟨4,3,[2]⟩
#guard index.lookup 10 == some ⟨4,10,[1]⟩
#guard index.lookup (10^60) == some ⟨2,10^60,[5]⟩
#guard (Tradeoff.index (A := Nat) []).minimum == none
#guard (Tradeoff.index (A := Nat) []).lookup 10 == none
#guard (Tradeoff.index [⟨0,0,[0]⟩]).lookup 0 == some ⟨0,0,[0]⟩

-- Vary all prices and usages from zero through two, retaining distinct identities.
private def compare (code : Nat) :=
  let rows := (List.range 4).map fun i =>
    let digit := code / (9^i) % 9
    Tradeoff.mk (digit/3) (digit%3) [i]
  let table := Tradeoff.index rows
  table.minimum == (rows.map Tradeoff.usage).min? &&
    (List.range 4).all fun budget => table.lookup budget == Tradeoff.bestWithin rows budget

#guard (List.range 6561).all compare

private def many (n : Nat) :=
  let table := BudgetIndex.build (fun i => n-i) id (List.range n)
  (List.range n).all fun b => table.lookup b == some b

#guard many 8192

end GamelibTest.BudgetIndex

#guard (Gamelib.BudgetIndex.inOrder id [9,6,3,1]).lookup 6 == some 6
#guard (Gamelib.BudgetIndex.inOrder id [7,2,5,1]).lookup 6 == some 2
#guard (Gamelib.BudgetIndex.inOrder id [9,6,3,1]).lookup 0 == none
