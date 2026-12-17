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
    let indexed := Window.select (slot ∘ Prod.fst) k xs.zipIdx
    subsets.contains kept && fits k kept &&
      (kept == xs) == fits k xs && Window.select slot k kept == kept &&
      indexed.map Prod.fst == kept &&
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

-- All requests overlap. Distinct IDs expose any reordering among tied windows.
private def burst := (List.range 100000).reverse
private def simultaneous (_ : Nat) : Window := ⟨0,1,by decide⟩
#guard Window.select simultaneous 0 burst == []
#guard Window.select simultaneous 100000 burst == burst
#guard Window.select simultaneous 100001 burst == burst
#guard Window.select simultaneous 3 [9,2,5,1] == [9,2,5]
#guard Window.select simultaneous 99999 burst == burst.take 99999

-- Two stop times share one start. Keep the earliest input at the tie boundary,
-- then return the winning IDs in input order, even when that differs from stop order.
private def paired (i : Nat) : Window := ⟨7,8 + i%2,by omega⟩
#guard Window.select paired 3 [9,2,7,4,1] == [9,2,4]
#guard Window.select paired 1 [9,2,7,4,1] == [2]
#guard Window.select paired 99999 burst == burst.filter (· != 1)

-- A single later start can reuse a slot at the exact stop of an earlier request.
#guard Window.select slot 1 [2,0,0,3] == [0,3]

-- Check both sides of the scan/index cutoff. The reference keeps rows in
-- consideration order and sorts by stop only when it needs to evict one.
private def reference (window : Nat → Window) (limit : Nat) (xs : List Nat) :=
  let order := xs.mergeSort fun a b => (window a).start ≤ (window b).start
  let winners := order.foldl (fun (kept : List Nat) a =>
    let placed := kept ++ [a]
    let live := placed.filter fun i => (window i).active (window a).start
    if limit < live.length then
      let loser := (live.mergeSort fun i j => (window i).stop ≤ (window j).stop).getLast?
      placed.filter fun i => some i != loser
    else placed) []
  xs.filter winners.contains

private def varying (seed i : Nat) : Window :=
  let start := (seed*i + i*i + i) % 19
  ⟨start, start + (i*7 + seed) % 41 + 1, by omega⟩

#guard (List.range 24).all fun seed =>
  let xs := (List.range 80).reverse
  [32,33,48].all fun k => Window.select (varying seed) k xs == reference (varying seed) k xs

-- The last arrival displaces the first one in the nested case. With equal
-- durations it loses instead. The IDs are in reverse start order.
private def nested (i : Nat) : Window := ⟨i,i + 2*(100000-i) + 1,by omega⟩
private def long (i : Nat) : Window := ⟨i,i+100000,by omega⟩
#guard Window.select nested 99999 burst == burst.take 99999
#guard Window.select long 99999 burst == burst.tail
#guard Window.select (fun i : Nat => ⟨i,i+33,by omega⟩) 33 staggered == staggered

end GamelibTest.Admission
