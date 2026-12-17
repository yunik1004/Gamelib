import Gamelib.Core.IndexedSearch

open Gamelib

#guard findSomeIndexed? (· > 0) (fun x i => some (x,i)) 12 [0,0,2,1] == some (2,14)
#guard findSomeIndexed? (· > 0) (fun x i => if x = 2 then some i else none) 0 [1,0,2,2] == some 2
#guard findSomeIndexed? (fun _ => false) (fun x i => some (x,i)) 0 [3] == none
#guard findSomeIndexed? (fun _ : Nat => true) (fun _ i => some i) 1 [] == none

#guard indicesWhere (· == "bell") ["bell","wind","bell","bell"] == [0,2,3]
#guard indicesWhere (fun _ => true) [7,7,7] == [0,1,2]
#guard indicesWhere (· > 5) [1,3,5] == []
#guard indicesWhere (fun _ : Nat => true) [] == []

-- Check every Boolean sequence through length ten by reading each position directly.
#guard (List.range 11).all fun n =>
  (List.range (2^n)).all fun mask =>
    let rows := (List.range n).map mask.testBit
    indicesWhere id rows == (List.range n).filter fun i => rows[i]? == some true

private def flagged (keep : Bool) (i : Nat) : Option Nat :=
  if keep then some (i * 2) else none

#guard filterMapIndexed flagged 3 [true,false,true,true] == [6,10,12]
#guard filterMapIndexed flagged 3 [] == []
#guard (List.range 11).all fun n =>
  (List.range (2^n)).all fun mask =>
    let rows := (List.range n).map mask.testBit
    let actual := filterMapIndexed flagged 17 rows
    actual == ((List.range n).filter mask.testBit).map (fun i => (17+i)*2) &&
      actual.head? == findSomeIndexed? (fun _ => true) flagged 17 rows

#guard filterMapIndexed flagged 2 (List.replicate 100000 false ++ [true]) == [200004]
