import Gamelib.Verification.CostRoute
import Gamelib.Verification.Tradeoffs

namespace GamelibTest.CostRoute
open Gamelib

private def shuttle : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a ≤ s || a > 3 then none
    else some ⟨a,[if a == s+1 then 2 else 20]⟩

private def price (_ _ : Nat) (c : Change Nat Nat) := c.signals.sum
private def search := shuttle.cheapest price [3,2,1] (· == 3)
#guard search 0 == .cutoff 0
#guard search 1 == .cutoff 2
#guard search 2 == .cutoff 4
#guard search 3 == .found 6 [1,2,3]
#guard shuttle.cheapest price [] (· == 0) 0 == .found 0 []
#guard shuttle.cheapest price [] (· == 1) 1 == .unreachable
#guard shuttle.cheapest price [3,2,1] (· == 4) 4 == .unreachable
#guard shuttle.cheapest price [1,1,1,3] (· == 3) 3 == .found 20 [3]
#guard shuttle.cheapest (fun _ _ _ => 0) [3,2,1] (· == 3) 2 == .found 0 [3]
#guard shuttle.cheapest (fun _ _ _ => 10^80) [3,2,1] (· == 3) 1 == .found (10^80) [3]
#guard (shuttle.pricedFrom price 0 5 [1,2,3]) == some (3,11)
#guard (shuttle.pricedFrom price 0 0 [1,1]).isNone

private def dist := Std.HashMap.ofList [(0,0),(1,2),(2,4),(3,6)]
private def verify := shuttle.checkCost price [3,2,1] (· == 3)
#guard verify dist (.found 6 [1,2,3])
#guard !verify dist (.found 5 [1,2,3])
#guard !verify dist (.found 20 [3])
#guard !verify (dist.erase 2) (.found 6 [1,2,3])
#guard !verify (dist.insert 2 20) (.found 20 [3])
#guard !verify dist (.cutoff 7)
#guard !verify dist .unreachable
#guard !shuttle.checkCost price [3] (· == 3) dist (.found 6 [1,2,3])

-- An action offered elsewhere is still illegal at the current state.
private def departures (s : Nat) := if s == 0 then [3,2,1] else [3]
#guard shuttle.cheapestBy price departures (· == 3) 3 == .found 20 [3]
#guard !shuttle.checkCostBy price departures (· == 3) dist (.found 6 [1,2,3])
#guard shuttle.pricedFromBy price departures 0 0 [1,2,3] == none
#guard shuttle.pricedFromBy price departures 1 5 [3] == some (3,25)
#guard shuttle.cheapestBy price (fun s => [s+1]) (· == 3) 2 == .cutoff 4
#guard shuttle.cheapestBy price (fun _ => []) (· == 0) 0 == .found 0 []

-- Each of the six directed edges is absent, free, costs one or costs two.
private def edge (code s t : Nat) : Option Nat :=
  if s == t then none else
    let index := 2*s + (if t < s then t else t-1)
    let digit := (code / (4^index)) % 4
    if digit == 0 then none else some (digit-1)

private def graph (code : Nat) : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s t => (edge code s t).map fun d => ⟨t,[d]⟩⟩

-- The unrestricted model gives missing edges a free ride. Only the local
-- choice function excludes them, even when a zero-cost edge would win.
private def unrestricted (code : Nat) : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s t => some ⟨t,[(edge code s t).getD 0]⟩⟩

private def outgoing (code s : Nat) :=
  [0,1,2].filter fun t => (edge code s t).isSome

-- A simple path in a three-state graph has at most two edges.
private def reference (code t : Nat) :=
  let through := [0,1,2].filterMap fun s => do
    let first ← edge code 0 s
    let second ← edge code s t
    return first + second
  ((if t == 0 then [0] else []) ++ (edge code 0 t).toList ++ through).min?

private def compareSearch (code t : Nat) :=
  let expected := reference code t
  let fixed := (graph code).cheapest price [0,1,2] (· == t) 3
  let dynamic := (unrestricted code).cheapestBy price (outgoing code) (· == t) 3
  if dynamic != fixed then false else
  match fixed with
  | .unreachable => expected.isNone
  | .found d path => expected == some d && (graph code).pricedFrom price 0 0 path == some (t,d)
  | _ => false

#guard (List.range 4096).all fun code => [0,1,2].all (compareSearch code)

-- Both services reach the same hub. Only the express leaves time for the transfer.
private def services : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a := match s,a with
    | 0,0 => some ⟨1,[1,8]⟩
    | 0,1 => some ⟨1,[5,4]⟩
    | 0,2 => some ⟨2,[12,2]⟩
    | 1,3 => some ⟨2,[2,3]⟩
    | _,_ => none

private def fare (_ _ : Nat) (c : Change Nat Nat) := c.signals[0]?.getD 0
private def time (_ _ : Nat) (c : Change Nat Nat) := c.signals[1]?.getD 0
private def travel (deadline : Nat) (limit : Nat := 6) :=
  services.cheapestWithin fare time deadline [0,1,2,3] (· == 2) limit

#guard travel 11 == .found 3 [0,3]
#guard travel 10 == .found 7 [1,3]
#guard travel 7 == .found 7 [1,3]
#guard travel 6 == .found 12 [2]
#guard travel 1 == .unreachable
#guard travel 10 1 == .cutoff 1
#guard services.cheapestWithin fare (fun _ _ _ => 0) 0 [0,1,2,3] (· == 2) 3 == .found 3 [0,3]
#guard services.cheapestWithin fare time 0 [] (· == 0) 0 == .found 0 []
#guard ((services.capped time 10).replay [0,3]).isNone
#guard match (services.capped time 10).replay [1,3] with
  | some c => c.state == (2,7) && c.signals == [5,4,2,3]
  | none => false

-- The same hub needs separate rows for the two arrival times.
private def arrivals := Std.HashMap.ofList [((0,0),0),((1,4),5),((1,8),1)]
private def verifyTrip (deadline : Nat) :=
  services.checkCostWithin fare time deadline [0,1,2,3] (· == 2) arrivals

#guard verifyTrip 7 (.found 7 [1,3])
#guard !verifyTrip 6 (.found 7 [1,3])
#guard !verifyTrip 10 (.found 3 [0,3])
#guard !verifyTrip 11 (.found 7 [1,3])
#guard verifyTrip 11 (.found 3 [0,3])
#guard verifyTrip 10 (.cutoff 7)
#guard !verifyTrip 10 (.cutoff 8)
#guard !verifyTrip 10 .unreachable
#guard !verifyTrip 10 .invalidCertificate
#guard services.checkCostWithin fare time 1 [0,1,2,3] (· == 2)
  (Std.HashMap.ofList [((0,0),0)]) .unreachable
#guard !services.checkCostWithin fare time 10 [0,1,2,3] (· == 2)
  (arrivals.erase (1,8)) (.found 7 [1,3])

private def serviceChoices : Nat → List Nat
  | 0 => [0,1,2]
  | 1 => [3]
  | _ => []

#guard services.checkCostWithinBy fare time 7 serviceChoices (· == 2) arrivals (.found 7 [1,3])
#guard !services.checkCostWithinBy fare time 7 (fun s => if s == 1 then [] else serviceChoices s)
  (· == 2) arrivals (.found 7 [1,3])
#guard services.checkCostWithinBy fare time 0 (fun _ => []) (· == 0) arrivals (.found 0 [])

example (s paid : Nat) (left right : List Nat) :
    services.pricedFromBy fare serviceChoices s paid (left ++ right) =
      (services.pricedFromBy fare serviceChoices s paid left).bind fun p =>
        services.pricedFromBy fare serviceChoices p.1 p.2 right :=
  services.pricedFromBy_append fare serviceChoices s paid left right

-- Each edge costs zero, one or two. Faster edges cost more.
private def elapsed (_ _ : Nat) (c : Change Nat Nat) := 2 - c.signals.sum

private def compareDeadline (code deadline : Nat) :=
  let direct := (edge code 0 2).filter fun d => 2-d ≤ deadline
  let via := (do
    let a ← edge code 0 1
    let b ← edge code 1 2
    if (2-a)+(2-b) ≤ deadline then some (a+b) else none : Option Nat)
  let expected := (direct.toList ++ via.toList).min?
  let fixed := (graph code).cheapestWithin price elapsed deadline [0,1,2] (· == 2) 15
  let dynamic := (unrestricted code).cheapestWithinBy price elapsed deadline
    (outgoing code) (· == 2) 15
  if dynamic != fixed then false else
  match fixed with
  | .unreachable => expected.isNone
  | .found d path =>
    expected == some d && (graph code).pricedFrom price 0 0 path == some (2,d) &&
    ((graph code).pricedFrom elapsed 0 0 path).any (fun (p : Nat × Nat) => p.2 ≤ deadline)
  | _ => false

#guard (List.range 4096).all fun code => (List.range 5).all (compareDeadline code)

private def options := services.tradeoffs fare time [0,1,2,3] (· == 2)
#guard options 2 == .cutoff
#guard match options 3 with
  | .complete ps =>
    ps.length == 3 && (Tradeoff.bestWithin ps 1).isNone &&
    Tradeoff.bestWithin ps 6 == some ⟨12,2,[2]⟩ &&
    Tradeoff.bestWithin ps 7 == some ⟨7,7,[1,3]⟩ &&
    Tradeoff.bestWithin ps 11 == some ⟨3,11,[0,3]⟩
  | _ => false

private def tripLabels := Std.HashMap.ofList
  [(0,[(0,0)]),(1,[(1,8),(5,4)]),(2,[(12,2),(7,7),(3,11)])]
private def trips : List (Tradeoff Nat) := [⟨12,2,[2]⟩,⟨7,7,[1,3]⟩,⟨3,11,[0,3]⟩]
private def certify := services.certifyTradeoffs fare time [0,1,2,3] (· == 2)
#guard certify tripLabels trips == .complete trips
#guard certify (tripLabels.erase 1) trips == .invalidCertificate
#guard certify (tripLabels.insert 1 [(1,8)]) trips == .invalidCertificate
#guard certify tripLabels trips.tail == .invalidCertificate
#guard certify tripLabels (⟨1,1,[2]⟩ :: trips) == .invalidCertificate
#guard certify tripLabels (trips ++ [⟨12,2,[9]⟩]) == .invalidCertificate
#guard certify tripLabels (⟨12,2,[9]⟩ :: trips) == .complete trips
#guard services.certifyTradeoffsBy fare time serviceChoices (· == 2) tripLabels trips ==
  .complete trips
#guard services.certifyTradeoffsBy fare time (fun _ => []) (· == 2) tripLabels trips ==
  .invalidCertificate
#guard services.certifyTradeoffs fare time [] (· == 2) (Std.HashMap.ofList [(0,[(0,0)])]) [] ==
  .complete []
#guard services.certifyTradeoffs fare time [] (· == 0) (Std.HashMap.ofList [(0,[(0,0)])]) [] ==
  .invalidCertificate

-- Waiting for free consumes a tick. Repeated waits never improve either measure.
private def waiting : Gamelib.System Bool Bool Unit :=
  ⟨false,fun _ go => some ⟨go,[]⟩⟩
private def energy (_ go : Bool) (_ : Change Bool Unit) := if go then 1 else 0
private def ticks (_ _ : Bool) (_ : Change Bool Unit) := 1
#guard waiting.cheapestWithin energy ticks (10^9) [false,true] id 10 == .cutoff 0
#guard waiting.tradeoffs energy ticks [false,true] id 1 == .complete [⟨1,1,[true]⟩]
#guard waiting.tradeoffs energy ticks [false] id 1 == .complete []
#guard waiting.tradeoffs energy ticks [] (!·) 0 == .complete [⟨0,0,[]⟩]

private def compareFrontier (code : Nat) :=
  let fixed := (graph code).tradeoffs price elapsed [0,1,2] (· == 2) 6
  let dynamic := (unrestricted code).tradeoffsBy price elapsed (outgoing code) (· == 2) 6
  if fixed != dynamic then false else
  match dynamic with
  | .complete ps =>
    let direct := (edge code 0 2).map fun d => (d,2-d)
    let via : Option (Nat × Nat) := do
      let a ← edge code 0 1
      let b ← edge code 1 2
      return (a+b,(2-a)+(2-b))
    let candidates := direct.toList ++ via.toList
    let expected := candidates.filter fun x =>
      !candidates.any fun y => y != x && y.1 ≤ x.1 && y.2 ≤ x.2
    let actual := ps.map fun (p : Tradeoff Nat) => (p.price,p.usage)
    actual.length == expected.length && expected.all actual.contains &&
      (List.range 5).all fun budget =>
        ((Tradeoff.bestWithin ps budget).map Tradeoff.price) ==
        ((candidates.filter (fun (p : Nat × Nat) => p.2 ≤ budget)).map Prod.fst).min?
  | _ => false

#guard (List.range 4096).all compareFrontier

-- Expansion counts must ignore stale queue entries even when a single
-- state offers many more actions than the rest of the graph.
private def replace : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => some ⟨s+1,[a]⟩⟩
private def offers (s : Nat) :=
  if s == 0 then (List.range 64).reverse else [1]
#guard replace.tradeoffsBy price price offers (· == 2) 1 == .cutoff
#guard replace.tradeoffsBy price price offers (· == 2) 2 == .complete [⟨1,1,[0,1]⟩]
#guard replace.tradeoffsBy price price (fun s => if s == 0 then [1] else []) (· == 2) 2 ==
  .complete []
#guard replace.tradeoffsBy price price offers (· == 0) 0 == .complete [⟨0,0,[]⟩]
#guard shuttle.tradeoffsBy price price departures (· == 3) 3 == .complete [⟨20,20,[3]⟩]
#guard services.tradeoffsBy fare time (fun s => if s == 0 then [0,1,2] else [3])
  (· == 2) 3 == options 3

-- Four arrivals at a shared hub exercise equal costs, predecessor coverage,
-- and removal of multiple queued labels when a later arrival improves both costs.
private def hub : Gamelib.System Nat Nat Empty := ⟨0,fun s _ => some ⟨s+1,[]⟩⟩

private def compareHub (code : Nat) :=
  let digit := fun i => code / (9^i) % 9
  let rows := (List.range 4).map fun i => Tradeoff.mk (digit i / 3) (digit i % 3) [i,0]
  let kept := rows.filter fun x => !rows.any fun y =>
    y.price ≤ x.price && y.usage ≤ x.usage &&
    (y.price < x.price || y.usage < x.usage || y.path < x.path)
  let cost := fun (s i : Nat) (_ : Change Nat Empty) => if s == 0 then digit i / 3 else 0
  let usage := fun (s i : Nat) (_ : Change Nat Empty) => if s == 0 then digit i % 3 else 0
  let inputs := fun s : Nat => if s == 0 then [0,1,2,3] else [0]
  let result := hub.tradeoffsBy cost usage inputs (· == 2) (kept.length+1)
  let pairs := kept.map fun x => (x.price,x.usage)
  let bounds := Std.HashMap.ofList [(0,[(0,0)]),(1,pairs),(2,pairs)]
  let certified := hub.certifyTradeoffsBy cost usage inputs (· == 2) bounds kept
  result == .complete kept && certified == .complete kept

#guard (List.range 6561).all compareHub

private def wideHub (n : Nat) :=
  let choices := List.range n
  let result := hub.tradeoffsBy (fun s i _ => if s == 0 then n-i else 0)
    (fun _ i _ => i) (fun s => if s == 0 then choices else [0]) (· == 2) (n+1)
  result == .complete (choices.map fun i => ⟨n-i,i,[i,0]⟩)

#guard wideHub 1024

-- Different goals can tie or dominate one another. Keep one replay per cost pair.
#guard shuttle.tradeoffs price price [3,2,1] (· > 0) 1 == .complete [⟨2,2,[1]⟩]
#guard match shuttle.tradeoffs price price [3,2] (· > 0) 1 with
  | .complete [p] => p.price == 20 && p.usage == 20
  | _ => false

-- Waiting advances an unbounded clock. A finished route covers all later waits.
private def timer : Gamelib.System Nat Bool Unit :=
  ⟨0,fun t finish => some ⟨if finish then 1 else t+2,[]⟩⟩
private def tickCost (_ : Nat) (_ : Bool) (_ : Change Nat Unit) := 1
private def finishCost (_ : Nat) (finish : Bool) (_ : Change Nat Unit) :=
  if finish then 1 else 0

#guard timer.tradeoffs tickCost tickCost [false,true] (· == 1) 1 == .complete [⟨1,1,[true]⟩]
#guard timer.tradeoffs tickCost tickCost [true,false] (· == 1) 1 == .complete [⟨1,1,[true]⟩]
#guard timer.tradeoffs tickCost tickCost [false,true] (· == 1) 0 == .cutoff
#guard timer.tradeoffs tickCost tickCost [false] (· == 1) 10 == .cutoff
#guard timer.tradeoffs finishCost tickCost [false,true] (· == 1) 10 == .cutoff

-- Waiting may improve one of the two measures. Pruning on price alone loses this route.
private def discounted (t : Nat) (finish : Bool) (_ : Change Nat Unit) :=
  if finish && t == 0 then 2 else 0
#guard timer.tradeoffs tickCost discounted [true,false] (· == 1) 1 == .cutoff
#guard timer.tradeoffs tickCost discounted [true,false] (· == 1) 2 ==
  .complete [⟨1,2,[true]⟩,⟨2,0,[false,true]⟩]

-- Each wait costs one of each measure. A direct goal with coordinates (a,b)
-- covers a branch after max a b waits, with at least one initial expansion.
private def pay (n : Nat) (_ : Nat) (finish : Bool) (_ : Change Nat Unit) :=
  if finish then n else 1

private def checkLimit (a b : Nat) (order : List Bool) :=
  let search := timer.tradeoffs (pay a) (pay b) order (· == 1)
  let bound := max 1 (max a b)
  search bound == .complete [⟨a,b,[true]⟩] && search (bound-1) == .cutoff

#guard (List.range 16).all fun a => (List.range 16).all fun b =>
  checkLimit a b [true,false] && checkLimit a b [false,true]

end GamelibTest.CostRoute
