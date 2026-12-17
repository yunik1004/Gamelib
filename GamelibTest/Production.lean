import Gamelib.Verification.Production
import Gamelib.Verification.RecipeCost
open Gamelib

namespace GamelibTest.Production

-- Settlement and opening requirements need only decidable equality.
private inductive Material where
  | ore | fuel
  deriving DecidableEq

private def refund : Exchange Material :=
  ⟨[(.ore,2),(.fuel,0),(.ore,1)],[(.ore,1),(.fuel,0),(.ore,4)]⟩

#guard (refund.settle (fun _ => 2)).isNone
#guard (refund.settle (fun _ => 3)).any fun s => s .ore == 5 && s .fuel == 3
#guard Exchange.required [refund,refund] .ore == 3
#guard Exchange.required [refund] .fuel == 0
#guard Exchange.required ([] : List (Exchange Material)) .ore == 0
#guard Exchange.canPay ([] : List (Material × Nat)) (fun _ => 0)

example (s : Stock Material) :
    Exchange.canPay refund.costs s ↔ sufficient s (Exchange.amount refund.costs) :=
  Exchange.canPay_iff refund.costs s

-- Debit each row immediately and credit outputs only after all debits succeed.
private def payRows (e : Exchange Material) (stock : Nat × Nat) : Option (Nat × Nat) := do
  let mut (ore, fuel) := stock
  for (k,n) in e.costs do
    match k with
    | .ore =>
      guard (n ≤ ore)
      ore := ore - n
    | .fuel =>
      guard (n ≤ fuel)
      fuel := fuel - n
  for (k,n) in e.outputs do
    match k with
    | .ore => ore := ore + n
    | .fuel => fuel := fuel + n
  return (ore,fuel)

private def samples : List (Exchange Material) :=
  (List.range 64).map fun bits =>
    let unit := fun i => (bits >>> i) % 2
    let rows := fun i => ([(.ore,unit i),(.fuel,unit (i+1)),(.ore,unit (i+2))] :
      List (Material × Nat))
    ⟨rows 0,rows 3⟩

#guard samples.all fun e => (List.range 3).all fun ore => (List.range 3).all fun fuel =>
  let stock : Stock Material := fun | .ore => ore | .fuel => fuel
  let expected := payRows e (ore,fuel)
  Exchange.canPay e.costs stock == expected.isSome &&
    ((e.settle stock).map fun s => (s .ore,s .fuel)) == expected

-- Four units cover all costs of either kind across two exchanges.
-- Vary one opening balance at a time and find the first successful run.
#guard samples.all fun a => samples.all fun b =>
  let succeeds := fun stock => ((payRows a stock).bind (payRows b)).isSome
  let need := Exchange.required [a,b]
  (List.range 5).find? (fun n => succeeds (n,4)) == some (need .ore) &&
    (List.range 5).find? (fun n => succeeds (4,n)) == some (need .fuel)

#guard match Exchange.runChecked (fun k : Material => if k == .ore then 7 else 3) [] with
  | .ok s => s .ore == 7 && s .fuel == 3
  | .error _ => false

#guard samples.all fun a => samples.all fun b =>
  (List.range 3).all fun ore => (List.range 3).all fun fuel =>
    let stock : Stock Material := fun | .ore => ore | .fuel => fuel
    let first := payRows a (ore,fuel)
    let last := first.bind (payRows b)
    match Exchange.runChecked stock [a,b] with
    | .error i => last.isNone && i == (if first.isNone then 0 else 1)
    | .ok s => last == some (s .ore,s .fuel)

-- Each step loses one unit but needs two on hand for the last debit.
#guard
  let step : Exchange Material := ⟨[(.ore,2)],[(.ore,1)]⟩
  let route := List.replicate 100000 step
  let stock : Stock Material := fun | .ore => 100001 | .fuel => 7
  Exchange.required route .ore == 100001 &&
    (Exchange.runChecked (fun _ => 100000) route matches .error 99999) &&
    match Exchange.runChecked stock route with
    | .ok s => s .ore == 1 && s .fuel == 7
    | .error _ => false

#guard
  let bulk : Exchange Material :=
    ⟨List.replicate 50000 (.ore,2),List.replicate 50000 (.ore,1)⟩
  let exactStock : Stock Material := fun | .ore => 100000 | .fuel => 7
  (bulk.settle (fun _ => 99999)).isNone &&
    (bulk.settle exactStock).any fun s => s .ore == 50000 && s .fuel == 7

private def smelt : Exchange Nat := ⟨[(0,1),(0,2),(1,1)],[(2,1),(1,1)]⟩
private def salvage : Exchange Nat := ⟨[(2,1)],[(0,4)]⟩
private def costly : Exchange Nat := ⟨[(2,1),(1,1)],[(0,4)]⟩
private def start : Stock Nat := fun k => if k == 0 then 3 else if k == 1 then 1 else 0

-- The catalyst has to be present up front, even though it is returned.
#guard [0,1,2].map (Exchange.required [smelt,salvage]) == [3,1,0]
#guard [0,1,2].map (Exchange.required [salvage,smelt]) == [0,1,1]
#guard [0,1,2].map (Exchange.required [smelt,smelt]) == [6,1,0]
#guard (Exchange.run (fun _ => 0) [smelt,salvage]).isNone
#guard (Exchange.run start [smelt,salvage]).any fun s => s 0 == 4 && s 1 == 1
#guard Exchange.grows [smelt,salvage] start 0 [] [smelt,salvage]
#guard !Exchange.grows [smelt,costly] start 0 [] [smelt,costly]
#guard !Exchange.grows [smelt] start 0 [] [smelt,salvage]
#guard !Exchange.grows [smelt,salvage] start 1 [] [smelt,salvage]

#guard match Exchange.audit [smelt,salvage] start 2 with
  | .growth 0 [] cycle => cycle == [smelt,salvage]
  | _ => false
#guard match Exchange.audit [smelt,costly] start 3 with
  | .bounded cap => [0,1,2].map cap == [4,1,1]
  | _ => false
#guard match Exchange.audit [smelt,salvage] start 1 with
  | .stateLimit => true
  | _ => false
#guard !Exchange.closed [smelt,salvage] start [start]
#guard !Exchange.closed [] start []
#guard match Exchange.audit [] start 1 with
  | .bounded cap => cap 0 == 3
  | _ => false

private def unlock : Exchange Nat := ⟨[(3,1)],[(0,3),(1,1)]⟩
#guard match Exchange.audit [unlock,smelt,salvage] (fun i => if i == 3 then 1 else 0) 3 with
  | .growth 0 setup cycle => setup == [unlock] && cycle == [smelt,salvage]
  | _ => false

-- Two binary resources, two recipes. A step that increases the total in
-- this family cannot decrease either resource. Replay all words up to length three.
private def entries (bits : Nat) :=
  [false,true].filterMap fun k => if bits.testBit (if k then 1 else 0) then some (k,1) else none
private def recipe (code : Nat) : Exchange Bool := ⟨entries code,entries (code / 4)⟩

private def compareSmall (code : Nat) : Bool :=
  let rules := [recipe code,recipe (code / 16)]
  let init := Exchange.amount (entries (code / 256))
  let extend := fun paths => paths ++ paths.flatMap fun path => rules.map (· :: path)
  let paths := extend (extend (extend [[]]))
  let stocks := paths.filterMap (Exchange.run init)
  let large := stocks.any fun s => s false + s true > 2
  match Exchange.audit rules init 6 with
  | .growth k setup cycle => large && Exchange.grows rules init k setup cycle
  | .bounded cap => !large && [false,true].all fun k =>
      cap k == stocks.foldl (fun v s => max v (s k)) 0
  | _ => false

#guard (List.range 1024).all compareSmall

private def target := [(2,1),(0,1),(1,1)]
#guard Exchange.checkProduction [smelt,salvage] start target [smelt,salvage,smelt]
#guard !Exchange.checkProduction [smelt] start target [smelt,salvage,smelt]
#guard !Exchange.checkProduction [smelt,salvage] start target [smelt,salvage]
#guard !Exchange.checkProduction [smelt] start [] [smelt,smelt]
#guard Exchange.checkProduction [] start [(0,2),(0,1)] []
#guard !Exchange.checkProduction [] start [(0,2),(0,2)] []
#guard Exchange.plan [smelt,salvage] start target 3 == .found [smelt,salvage,smelt]
#guard Exchange.plan [smelt,salvage] start target 2 == .cutoff
#guard Exchange.plan [smelt,salvage] start [(3,1)] 0 == .unreachable
#guard Exchange.plan [smelt] start [(0,3)] 0 == .found []
#guard Exchange.plan [smelt] start [(0,2),(0,2)] 1 == .unreachable
#guard Exchange.plan [smelt] (fun k => if k == 0 then 3 else 0) [(2,1)] 2 == .unreachable

-- Each split of twelve units between the two inputs has different opening costs.
-- The byproduct never occurs as a cost. The goal includes repeated and zero entries.
private def left : Exchange Nat := ⟨[(0,1)],[(2,1),(3,2)]⟩
private def right : Exchange Nat := ⟨[(1,1)],[(2,1)]⟩
private def mixed := Exchange.amount [(0,5),(1,7)]
private def dozen := [(2,5),(4,0),(2,7)]
#guard Exchange.plan [left,right] mixed dozen 11 == .cutoff
#guard match Exchange.plan [left,right] mixed dozen 12 with
  | .found path => path.length == 12 && path.count left == 5 && path.count right == 7 &&
      (Exchange.run mixed path).any fun s => s 2 == 12 && s 3 == 10
  | _ => false

-- Compare backward search with direct execution of every word through length three.
private def comparePlans (code : Nat) : Bool :=
  let rules := [recipe code,recipe (code / 16)]
  let init := Exchange.amount (entries (code / 256))
  let goal := entries (code / 1024)
  let meets := fun p => (Exchange.run init p).any fun s => goal.all fun (k,n) => n ≤ s k
  let extend := fun paths => paths.flatMap fun path => rules.map (· :: path)
  let pairs := extend (extend [[]])
  let paths := [[]] ++ extend [[]] ++ pairs ++ extend pairs
  (paths.all fun p => Exchange.checkProduction rules init goal p == meets p) &&
  match Exchange.plan rules init goal 3, paths.find? meets with
  | .found p, some q => meets p && p.length == q.length && p.all (rules.contains ·)
  | .unreachable, none | .cutoff, none => true
  | _, _ => false

#guard (List.range 4096).all comparePlans

-- Two alternative inputs and a direct grant. Equivalent paths share one grant.
private def options := Exchange.supplies [left,right,left] (fun _ => 0) [(2,1)] 100000
#guard options.length == 3
#guard [0,1,2].all fun k => options.any fun x => x.extra == [(k,1)]
#guard !(options.any (·.fits (Exchange.amount [(3,2)])))
#guard (Exchange.supplies [left,right] mixed [(2,1)] 1).map (·.extra) == [[]]
#guard (Exchange.supplies [smelt] start [(0,4),(0,2),(1,1)] 0).map (·.extra) == [[(0,3)]]
#guard (Exchange.supplies [smelt] (Exchange.amount [(0,3)]) [(2,1)] 1).any fun x =>
  x.extra == [(1,1)] && x.steps == [smelt]

-- The same currency buys a shortcut, or the player can gather it for free.
private def gather : Exchange Nat := ⟨[],[(0,1)]⟩
private def spend : Exchange Nat := ⟨[(0,2)],[(1,1)]⟩
private def waitStep : Exchange Nat := ⟨[],[]⟩
private def choices := Exchange.supplyFrontier [waitStep,gather,spend] (fun _ => 0) [(1,1)] 100000
#guard choices.length == 4
#guard choices.any fun p => p.extra == [(1,1)] && p.steps == []
#guard choices.any fun p => p.extra == [(0,2)] && p.steps == [spend]
#guard choices.any fun p => p.extra == [(0,1)] && p.steps == [gather,spend]
#guard choices.any fun p => p.extra == [] && p.steps == [gather,gather,spend]
#guard (Exchange.supplyFrontier [gather,spend] (Exchange.amount [(0,2)]) [(1,1)] 3).any
  fun p => p.extra == [] && p.steps == [spend]
#guard Exchange.supplyFrontier [spend] (fun _ => 0) [] 0 == [⟨[],[]⟩]

private def compareGrants (code : Nat) : Bool :=
  let rules := [recipe code,recipe (code / 16)]
  let init := Exchange.amount (entries (code / 256))
  let goal := entries (code / 1024)
  let grants := Exchange.supplies rules init goal 2
  let frontier := Exchange.supplyFrontier rules init goal 2
  let paths := [[]] ++ rules.map (fun r => [r]) ++ rules.flatMap fun x => rules.map fun y => [x,y]
  (List.range 4).all fun bits =>
    let budget := Exchange.amount (entries bits)
    let stock := fun k => init k + budget k
    let feasible := paths.filter fun p =>
      (Exchange.run stock p).any fun s => goal.all fun (k,n) => n ≤ s k
    (grants.any (·.fits budget)) == !feasible.isEmpty && [0,1,2].all fun deadline =>
      (frontier.any fun x => x.fits budget && x.steps.length ≤ deadline) ==
        (feasible.any fun p => p.length ≤ deadline)

#guard (List.range 4096).all compareGrants

-- A direct recipe is slower than making and using an intermediate resource.
private def direct : Exchange Nat := ⟨[(0,1)],[(2,1)]⟩
private def first : Exchange Nat := ⟨[(0,1)],[(1,1)]⟩
private def finish : Exchange Nat := ⟨[(1,1)],[(2,1)]⟩
private def timed := [direct,first,finish]
private def ticks (r : Exchange Nat) := if r == direct then 9 else 2
#guard Exchange.totalCost ticks (direct :: List.replicate 99999 finish) == 200007
private def one := Exchange.amount [(0,1)]
#guard Exchange.planWithin timed one [(2,1)] ticks 9 2 == .found [direct]
#guard Exchange.planWithin timed one [(2,1)] ticks 4 2 == .found [first,finish]
#guard Exchange.planWithin timed one [(2,1)] ticks 4 1 == .cutoff
#guard Exchange.planWithin timed one [(2,1)] ticks 3 4 == .unreachable
#guard Exchange.leastCost timed one [(2,1)] ticks 2 == some [first,finish]
#guard Exchange.leastCost timed one [(2,1)] ticks 1 == some [direct]
#guard Exchange.leastCost timed one [(2,1)] ticks 0 == none
#guard Exchange.leastCost timed one [(0,1)] ticks 0 == some []
#guard Exchange.leastCost timed one [(2,2)] ticks 3 == none
#guard Exchange.planWithin timed one [(2,1)] (fun _ => 0) 0 1 == .found [direct]
#guard Exchange.leastCost timed one [(2,1)] (fun r => if r == direct then 1 else 0) 2 ==
  some [first,finish]

-- Each base-four digit selects a price. Enumerate all words independently.
private def priceCheck (code : Nat) : Bool :=
  let price := fun r => if r == direct then code % 4 else if r == first then code / 4 % 4
    else code / 16
  let words := [[]] ++ timed.map (fun r => [r]) ++ timed.flatMap fun x => timed.map fun y => [x,y]
  let wins := words.filter fun p => (Exchange.run one p).any fun s => s 2 ≥ 1
  let sum := fun p => p.foldl (fun n r => n + price r) 0
  let cheapest := match Exchange.leastCost timed one [(2,1)] price 2 with
    | none => wins.isEmpty
    | some p => wins.contains p && wins.all fun q => sum p ≤ sum q
  cheapest && (List.range 7).all fun budget =>
    let within := wins.filter fun p => sum p ≤ budget
    match Exchange.planWithin timed one [(2,1)] price budget 2 with
    | .found p => within.contains p && within.all fun q => p.length ≤ q.length
    | .cutoff | .unreachable => within.isEmpty
    | .invalidCertificate => false

#guard (List.range 64).all priceCheck

-- The two-step result costs four ticks. Every longer sequence costs at least six.
example (other : List (Exchange Nat)) (ok : Exchange.Produces timed one [(2,1)] other) :
    4 ≤ Exchange.totalCost ticks other := by
  have found : Exchange.leastCost timed one [(2,1)] ticks 2 = some [first,finish] := by decide
  have lower : ∀ e ∈ timed, 2 ≤ ticks e := by
    intro e _
    unfold ticks
    split <;> decide
  exact (Exchange.leastCost_global ticks timed one [(2,1)] 2 2 found lower (by decide)).2 other ok

end GamelibTest.Production
