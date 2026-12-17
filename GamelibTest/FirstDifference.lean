import Gamelib.Core.FirstDifference

namespace GamelibTest.FirstDifference
open Gamelib

private def records := [(2,"intro"),(5,"open"),(5,"close")]
#guard firstDifferenceBy? Prod.fst id records [2,5,5] == none
#guard firstDifferenceBy? Prod.fst id records [2,5] == some 2
#guard firstDifferenceBy? Prod.fst id records [3,5,5] == some 0
#guard firstDifferenceBy? Prod.fst id records [2,5,5,6] == some 3
#guard firstDifferenceBy? Prod.fst id ([] : List (Nat × String)) [] == none

private def samples := (List.range 6).flatMap fun size =>
  (List.range (2^size)).map fun mask => (List.range size).map mask.testBit

private def agrees (xs ys : List Bool) :=
  let expected := (List.range (max xs.length ys.length)).find? fun i => xs[i]? != ys[i]?
  firstDifferenceBy? id id xs ys == expected

#guard samples.length == 63
#guard samples.all fun xs => samples.all (agrees xs)

end GamelibTest.FirstDifference
