import Gamelib.Time.Admission

namespace GamelibTest.Admission
open Gamelib

private def windows : List Window :=
  [{start := 0, stop := 1},{start := 0, stop := 2},{start := 0, stop := 3},
   {start := 1, stop := 2},{start := 1, stop := 3},{start := 2, stop := 3}]

private def codes (n : Nat) := (List.range 4).map fun i => n / 6^i % 6
private def slot (n : Nat) := windows[n]?.getD {start := 0, stop := 1}

private def check (n : Nat) : Bool :=
  let xs := codes n
  let subsets := (List.range 16).map fun mask =>
    (xs.zipIdx.filter fun (_,i) => mask.testBit i).map Prod.fst
  let fits := fun k (ys : List Nat) =>
    (List.range 3).all fun t => (ys.filter fun i => (slot i).active t).length ≤ k
  let done := fun t (ys : List Nat) => (ys.filter fun i => (slot i).stop ≤ t).length
  [0,1,2,3,4].all fun k =>
    let kept := Window.select slot k xs
    subsets.contains kept && fits k kept &&
      subsets.all fun ys => !fits k ys ||
        [1,2,3].all fun t => done t ys ≤ done t kept

#guard (List.range 1296).all check
#guard Window.select slot 2 [] == []
#guard Window.select slot 1 [2,5,3,0] == [5,3,0]
#guard Window.select slot 2 [2,5,3,0,2] == [2,5,3,0]
#guard Window.select slot 2 [1,1,1] == [1,1]

-- A later arrival loses the tie at a shared stop, even if it appears first in the input.
#guard Window.select slot 1 [4,2] == [2]
#guard Window.select (fun _ : Nat => slot 2) 2 [7,8,9] == [7,8]

private def staggered := (List.range 10000).reverse
#guard (Window.select (fun i : Nat => ⟨i,i+8,by omega⟩) 3 staggered).length == 3750

end GamelibTest.Admission
