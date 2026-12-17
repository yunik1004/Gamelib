import Gamelib.Core.Grouping.Hashed

namespace GamelibTest.GroupingHashed
open Gamelib

private structure Key where
  code : Nat
  deriving DecidableEq

private instance : Hashable Key := ⟨fun _ => 0⟩

private def rows : List (Key × Nat) :=
  [(⟨2⟩,4),(⟨1⟩,7),(⟨2⟩,5),(⟨1⟩,7),(⟨2⟩,4)]

private def values := groupValuesByKey Prod.fst Prod.snd rows
#guard values.getD ⟨2⟩ [] == [4,5,4]
#guard values.getD ⟨1⟩ [] == [7,7]
#guard values[Key.mk 3]? == none
#guard (groupValuesByKey Prod.fst id rows).getD ⟨1⟩ [] == [(⟨1⟩,7),(⟨1⟩,7)]
#guard (groupValuesByKey Prod.fst Prod.snd ([] : List (Key × Nat))).isEmpty

private def collisions (n : Nat) : Bool :=
  let xs := List.range n
  let bucket := fun i => Key.mk (i % 64)
  let project := fun i => i % 17
  let groups := groupValuesByKey bucket project xs
  (List.range 65).all fun k =>
    groups.getD ⟨k⟩ [] == (xs.filter fun i => bucket i == ⟨k⟩).map project

#guard collisions 4096

end GamelibTest.GroupingHashed
