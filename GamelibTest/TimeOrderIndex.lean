import Gamelib.Time.Order.Index

open Gamelib

private def tick (r : Nat × Nat) := r.1
private def rows := [(7,1),(2,2),(5,3),(2,4),(7,5)]
private def idx := TimeOrder.prepare tick rows

#guard (idx.lookup 1).latest? == none
#guard (idx.lookup 2).latest? == some (2,4)
#guard (idx.lookup 7).latest? == some (7,5)
#guard (idx.lookup 2).remaining == [(5,3),(7,1),(7,5)]
#guard idx.fromTick 2 == [(2,2),(2,4),(5,3),(7,1),(7,5)]
#guard idx.fromTick (10^30) == []
#guard idx.atTick 2 == [(2,2),(2,4)]
#guard idx.atTick 4 == []
#guard (idx.lookup 2).advance tick 1 == ([],idx.lookup 2)
#guard (idx.lookup 2).advance tick 7 == ([(5,3),(7,1),(7,5)],idx.lookup 7)
#guard idx.range 2 7 == [(2,2),(2,4),(5,3)]
#guard idx.range 7 8 == [(7,1),(7,5)]
#guard idx.range 7 7 == []
#guard idx.range 8 0 == []
#guard (TimeOrder.prepare tick []).range 0 10 == []

-- Enumerate every four-row schedule over ticks 0, 1 and 2.
private def compare (n : Nat) :=
  let xs := (List.range 4).map fun i => ((n / 3^i) % 3,i)
  let reader := TimeOrder.prepare tick xs
  let ordered := (List.range 3).flatMap fun t => xs.filter (fun x => tick x == t)
  (List.range 5).reverse.all fun start =>
    let result := reader.lookup start
    reader.start.advance tick start ==
      (ordered.filter (tick · ≤ start),result) &&
    result.latest? == (ordered.filter (tick · ≤ start)).getLast? &&
    result.remaining == ordered.filter (start < tick ·) &&
    reader.atTick start == xs.filter (fun x => tick x == start) &&
    reader.fromTick start == ordered.filter (start ≤ tick ·) &&
    (List.range 5).all fun stop =>
      result.advance tick stop ==
        (ordered.filter (fun x => start < tick x && tick x ≤ stop),reader.lookup (max start stop)) &&
      reader.range start stop == ordered.filter (fun x => start ≤ tick x && tick x < stop)

#guard (List.range 81).all compare

example {A : Type} (time : A → Nat) (xs : List A) (start stop : Nat) :
    (TimeOrder.prepare time xs).range start stop =
      (TimeOrder.sort time xs).filter (fun x => start ≤ time x && time x < stop) :=
  TimeOrder.prepare_range time xs start stop

-- Long reverse input and two records at every tick, with the larger one first.
private def large : Bool :=
  let reader := TimeOrder.prepare (fun n : Nat => n / 2) (List.range 100000).reverse
  let all := reader.range 0 50000
  all.length == 100000 && all.head? == some 1 && all.getLast? == some 99998 &&
    (List.range 10000).all fun i =>
      let t := (i * 3347) % 50000
      reader.range t (t+1) == [2*t+1,2*t] && (reader.lookup t).latest? == some (2*t)

#guard large
