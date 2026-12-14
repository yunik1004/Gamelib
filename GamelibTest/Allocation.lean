import Gamelib.Time.Allocation

open Gamelib
namespace AllocationTest

abbrev Item := Nat × Int

def pool (limit : Nat) : Capacity Item := ⟨limit,Prod.fst⟩
def clips : List Item := [(6,9),(5,7),(5,7)]

#guard (pool 10).select clips == [(6,9)]
#guard ((pool 10).allocate Prod.snd clips).tasks == [(5,7),(5,7)]
#guard ((pool 10).frontier Prod.snd clips).map (fun p => (p.used,p.score)) ==
  [(0,0),(5,7),(6,9),(10,14)]
#guard (Capacity.Allocation.atMost ((pool 10).frontier Prod.snd clips) 7).tasks == [(6,9)]
#guard ((pool 10).allocate Prod.snd [(9,8),(6,8)]).tasks == [(6,8)]
#guard ((pool 0).allocate Prod.snd [(0,-1),(0,3),(0,3),(1,20)]).tasks == [(0,3),(0,3)]
#guard ((pool 5).allocate Prod.snd []).tasks == []
#guard ((pool 5).allocate Prod.snd [(6,7),(8,1)]).tasks == []
#guard ((pool 10).allocate Prod.snd [(1,-2),(4,-3)]).tasks == []
#guard ((pool 1000000000).allocate Prod.snd
  [(1000000000,6),(500000000,5),(500000000,5)]).score == 10

def seats : Capacity String := {limit := 2}
#guard (seats.allocate (fun _ => 1) ["a","b","c"]).tasks == ["a","b"]
#guard ((pool 4).allocate Prod.snd [(2,2),(4,4),(2,2)]).tasks == [(2,2),(2,2)]
#guard ((pool 4).allocate Prod.snd [(4,4),(2,2),(2,2)]).tasks == [(4,4)]

-- Enumerate every sublist with inclusion first to break exact ties.
private def subsets : List Item → List (List Item)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest.map (x :: ·) ++ rest

private def brute (items : List Item) (limit : Nat) : List Item :=
  let choices := (subsets items).filter fun xs => (pool limit).load xs ≤ limit
  let score := Capacity.totalValue (T := Item) Prod.snd
  let cost := (pool limit).load
  let best := choices.foldl (fun z xs => max z (score xs)) 0
  let winners := choices.filter (fun xs => score xs == best)
  let least := winners.foldl (fun z xs => min z (cost xs)) limit
  (winners.find? (fun xs => cost xs == least)).getD []

private def check (xs : List Item) : Bool :=
  let ps := (pool 6).frontier Prod.snd xs
  (List.range 7).all fun limit =>
    let want := brute xs limit
    let p := Capacity.Allocation.atMost ps limit
    p.tasks == want && p.used == (pool limit).load want &&
      p.score == Capacity.totalValue Prod.snd want &&
      ((pool limit).allocate Prod.snd xs).tasks == want

private def casesOf : Nat → List (List Item)
  | 0 => [[]]
  | n+1 =>
    let rest := casesOf n
    [(0,0),(0,2),(1,-1),(1,2),(2,4),(3,5)].flatMap fun x => rest.map (x :: ·)

#guard (casesOf 4).all check
end AllocationTest
