import Gamelib.Core.Budget
import Gamelib.Verification.Orbit

namespace GamelibTest.Orbit
open Gamelib

private def next (n : Nat) : Except Unit Nat :=
  if n == 6 then .error () else .ok (if n == 4 then 2 else n+1)

#guard Orbit.scan next 0 4 == .cutoff 4
#guard Orbit.scan next 0 5 == .cycle 2 5 2
#guard Orbit.scan next 0 100000 == .cycle 2 5 2
#guard Orbit.scan next 5 1 == .cutoff 6
#guard Orbit.scan next 5 2 == .stopped 1 6 ()
#guard Orbit.scan next 6 0 == .cutoff 6
#guard Orbit.scan next 6 1 == .stopped 0 6 ()
#guard Orbit.scan (fun n => (.ok (n+1) : Except Unit Nat)) 0 20000 == .cutoff 20000

-- Enumerate the state at each index from scratch and compare all earlier indices.
private def reference (step : Nat → Except Unit Nat) (start limit : Nat) : Orbit.Result Nat Unit :=
  Id.run do
    for j in [:limit+1] do
      let .ok s := Orbit.after step start j | continue
      for i in [:j] do
        if (Orbit.after step start i).toOption == some s then return .cycle i j s
      if j == limit then return .cutoff s
      if let .error e := step s then return .stopped j s e
    return .cutoff start

private def graph (code s : Nat) : Except Unit Nat :=
  let v := code / (5^s) % 5
  if v == 4 then .error () else .ok v

#guard (List.range 625).all fun code => (List.range 4).all fun start =>
  (List.range 6).all fun limit =>
    Orbit.scan (graph code) start limit == reference (graph code) start limit

private def read (t : Orbit.Table Nat Unit) (n : Nat) :=
  (t.get? n).map Except.toOption

private def cycleTable := Orbit.prepare next 0 5
#guard cycleTable.states == #[0,1,2,3,4]
#guard read cycleTable (10^100) == some (some 4)
#guard read cycleTable (10^100+1) == some (some 2)
#guard read (Orbit.prepare next 5 2) 1 == some (some 6)
#guard read (Orbit.prepare next 5 2) 2 == some none
#guard read (Orbit.prepare next 5 2) (10^100) == some none
#guard read (Orbit.prepare next 5 1) 1 == some (some 6)
#guard read (Orbit.prepare next 5 1) 2 == none
#guard read (Orbit.prepare next 6 0) 0 == some (some 6)
#guard read (Orbit.prepare next 6 0) 1 == none

private def compareQueries (code start limit : Nat) :=
  let table := Orbit.prepare (graph code) start limit
  let bounded := match reference (graph code) start limit with
    | .cutoff _ => true
    | _ => false
  (List.range 9).all fun n =>
    let expected := if bounded && n > limit then none
      else some (Orbit.after (graph code) start n).toOption
    read table n == expected

#guard (List.range 625).all fun code => (List.range 4).all fun start =>
  (List.range 6).all fun limit => compareQueries code start limit

private def change (s : Nat) : Int := if s == 3 then 7 else -2
private def income := cycleTable.totals change
#guard income.sums == #[0,-2,-4,-6,1,-1]
#guard income.get? (2 + 3*10^30) == some (3*10^30-4)
#guard income.get? (3 + 3*10^30) == some (3*10^30-6)
#guard (cycleTable.totals (fun _ => -1)).get? (10^30) == some (-(10^30))
#guard ((Orbit.prepare next 5 2).totals change).get? 1000 == some (-2)
#guard ((Orbit.prepare next 6 1).totals change).get? 1000 == some 0
#guard ((Orbit.prepare next 5 1).totals change).get? 1 == some (-2)
#guard ((Orbit.prepare next 5 1).totals change).get? 2 == none

private def directTotal (code start count : Nat) : Int := Id.run do
  let mut current := start
  let mut balance := 0
  for _ in [:count] do
    let .ok t := graph code current | break
    balance := balance + change current
    current := t
  return balance

#guard (List.range 625).all fun code => (List.range 4).all fun start =>
  let totals := (Orbit.prepare (graph code) start 4).totals change
  (List.range 13).all fun n => totals.get? n == some (directTotal code start n)

#guard income.reserve == .sufficient 6
#guard (cycleTable.totals (fun s => if s == 3 then 4 else -2)).reserve == .sufficient 6
#guard (cycleTable.totals (fun s => if s < 2 then 1000 else -2)).reserve == .draining 6 3
#guard (cycleTable.totals (fun _ => 0)).reserve == .sufficient 0
#guard ((Orbit.prepare next 5 2).totals change).reserve == .sufficient 2
#guard ((Orbit.prepare next 6 1).totals change).reserve == .sufficient 0
#guard ((Orbit.prepare next 0 2).totals change).reserve == .cutoff 4
#guard ((Orbit.prepare next 0 0).totals change).reserve == .cutoff 0

#guard income.reserve.canFund? 5 == some false
#guard income.reserve.canFund? 6 == some true
#guard ((Orbit.prepare next 0 2).totals change).reserve.canFund? 3 == some false
#guard ((Orbit.prepare next 0 2).totals change).reserve.canFund? 4 == none
#guard ((Orbit.prepare next 0 0).totals change).reserve.canFund? 0 == none
#guard ((Orbit.prepare next 6 1).totals change).reserve.canFund? 0 == some true
#guard (cycleTable.totals (fun _ => -1)).reserve.canFund? (10^30) == some false

-- Compare prefix minima with the backward reserve calculation over individual deltas.
private def referenceReserve (code start limit : Nat) : Orbit.Reserve :=
  let deltas := (List.range limit).filterMap fun n =>
    match Orbit.after (graph code) start n, Orbit.after (graph code) start (n+1) with
    | .ok s, .ok _ => some (change s)
    | _, _ => none
  let need := (Budget.required deltas).toNat
  match reference (graph code) start limit with
  | .cutoff _ => .cutoff need
  | .stopped .. => .sufficient need
  | .cycle i j _ =>
    let net := ((deltas.take j).drop i).sum
    if net < 0 then .draining (-net).toNat (j-i) else .sufficient need

#guard (List.range 625).all fun code => (List.range 4).all fun start =>
  (List.range 6).all fun limit =>
    ((Orbit.prepare (graph code) start limit).totals change).reserve ==
      referenceReserve code start limit

#guard income.firstShortage 6 == .safe
#guard income.firstShortage 5 == .atTick 3
#guard ((Orbit.prepare next 0 2).totals change).firstShortage 4 == .cutoff
#guard ((Orbit.prepare next 0 2).totals change).firstShortage 3 == .atTick 2
#guard ((Orbit.prepare next 5 2).totals change).firstShortage 2 == .safe
#guard ((Orbit.prepare next 5 2).totals change).firstShortage 1 == .atTick 1
#guard (cycleTable.totals (fun _ => -1)).firstShortage (10^80) == .atTick (10^80+1)
-- A zero balance midway through a losing cycle still covers that tick.
private def dip := cycleTable.totals (fun s => if s == 3 then 3 else -2)
#guard dip.firstShortage 6 == .atTick 6
#guard dip.firstShortage (6 + 10^40) == .atTick (6 + 3*10^40)

private def firstByReplay (code start stock steps : Nat) : Option Nat := Id.run do
  let mut current := start
  let mut balance : Int := stock
  for i in [:steps] do
    let .ok t := graph code current | break
    balance := balance + change current
    if balance < 0 then return some (i+1)
    current := t
  return none

-- A losing cycle in these four-state graphs cannot contain the +7 state.
-- It spends two units every tick after at most one +7 credit.
private def compareShortages (code start limit : Nat) :=
  let totals := (Orbit.prepare (graph code) start limit).totals change
  let bounded := match reference (graph code) start limit with
    | .cutoff _ => true
    | _ => false
  let reserve := totals.reserve
  [0,1,2,7,12].all fun stock =>
    let expected := match firstByReplay code start stock (if bounded then limit else 24) with
      | some n => Orbit.Shortage.atTick n
      | none => if bounded then .cutoff else .safe
    let funded := match expected with
      | .atTick _ => some false
      | .safe => some true
      | .cutoff => none
    totals.firstShortage stock == expected && reserve.canFund? stock == funded

#guard (List.range 625).all fun code => (List.range 4).all fun start =>
  (List.range 6).all fun limit => compareShortages code start limit

end GamelibTest.Orbit
