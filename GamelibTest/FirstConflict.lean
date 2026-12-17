import Gamelib.Core.Grouping.FirstConflict
import Gamelib.Core.Grouping.Conflicts
import Gamelib.Core.Grouping.Ordered

namespace GamelibTest.FirstConflict
open Gamelib

private structure Row where
  index : Nat
  key : Nat
  value : Nat
  deriving DecidableEq

private structure Key where
  id : Nat
  deriving DecidableEq

private instance : Hashable Key where
  hash _ := 0

private def bucket (r : Row) : Key := ⟨r.key⟩

private def rows : List Row := [⟨0,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨3,1,1⟩,⟨4,0,1⟩]

#guard keyConflictIndexed? bucket Row.value [] == none
#guard keyConflictIndexed? bucket Row.value (rows.take 3) == none
#guard keyConflictIndexed? bucket Row.value rows == some (⟨1,1,0⟩,⟨3,1,1⟩)
#guard conflictingPairsBy bucket Row.value rows == [(0,4),(1,3),(2,3)]

-- Any later rows preserve the original pair, even across search implementations.
example {xs : List Row} {x y : Row} (rest : List Row)
    (found : keyConflictIndexed? Row.key Row.value xs = some (x,y)) :
    keyConflict? Row.key Row.value (xs ++ rest) = some (x,y) := by
  rw [keyConflictIndexed?_eq_some_iff] at found
  rw [keyConflict?_eq_some_iff]
  exact found.append rest

#guard keyConflictIndexed? bucket Row.value (rows.take 4) == some (⟨1,1,0⟩,⟨3,1,1⟩)
#guard keyConflictIndexed? bucket Row.value (rows.drop 2) == some (⟨2,1,0⟩,⟨3,1,1⟩)

-- Try each second index in order and scan only the rows before it.
private def reference (xs : List Row) :=
  xs.findSome? fun y =>
    ((xs.take y.index).find? fun x => x.key == y.key && x.value != y.value).map (·,y)

-- Every six-row sequence over two keys and two values, with a constant hash.
#guard (List.range 4096).all fun n =>
  let xs := (List.range 6).map fun i => Row.mk i (n / 4^i % 2) (n / 4^i / 2 % 2)
  let found := keyConflictIndexed? bucket Row.value xs
  found == reference xs &&
    found == keyConflict? Row.key Row.value xs &&
    found.isNone == consistentBy bucket Row.value xs

#guard keyConflictIndexed? (fun _ => 0) (· / 100000) (List.range 100001) == some (0,100000)

end GamelibTest.FirstConflict
