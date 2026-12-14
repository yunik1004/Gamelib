import Gamelib.Simulation.StockAttempt

namespace GamelibTest.StockAttempt
open Gamelib

private def stock (keys energy : Nat) : Stock Bool := fun k => if k then keys else energy
private def amounts (s : Stock Bool) := (s true,s false)
private abbrev Trial := FirstHit.StockAttempt Bool Bool
private def half : Distribution Bool := ⟨[(false,1),(true,1)],by decide⟩

-- The third attempt refunds everything on a miss but must still be paid for.
private def route : List Trial := [
  ⟨[(true,1),(true,1),(false,1)],[(true,1),(false,1),(false,1)],half⟩,
  ⟨[(true,1),(false,2)],[(true,1)],half⟩,
  ⟨[(true,1),(false,1)],[(true,1),(false,1)],.certain true⟩]

#guard (FirstHit.minimumStock id route (1/2)).map amounts == some (2,1)
#guard (FirstHit.minimumStock id route (3/4)).map amounts == some (2,1)
#guard (FirstHit.minimumStock id route 1).map amounts == some (2,2)
#guard (FirstHit.minimumStock id route 0).map amounts == some (0,0)
#guard (FirstHit.minimumStock id route (5/4)).isNone
#guard (FirstHit.minimumGrant id route (stock 8 1) 1).map amounts == some (0,1)
#guard (FirstHit.minimumGrant id route (stock 1 5) 1).map amounts == some (1,0)
#guard (FirstHit.minimumGrant id route (stock 2 2) 1).map amounts == some (0,0)
#guard (FirstHit.minimumGrant id (route.take 2) (stock 99 99) 1).isNone
#guard FirstHit.affordableWithStock route (stock 1 20) == 0
#guard FirstHit.affordableWithStock route (stock 2 1) == 2
#guard FirstHit.probabilityWithStock id route (stock 2 1) == 3/4
#guard FirstHit.probabilityWithStock id route (stock 2 2) == 1
#guard (FirstHit.stockDraw id route (stock 2 1)).entries == [(some 1,2),(some 2,1),(none,1)]
#guard (FirstHit.stockDraw id [] (stock 0 0)).entries == [(none,1)]
#guard (FirstHit.minimumStock id ([] : List Trial) 1).isNone
#guard (FirstHit.minimumStock id ([] : List Trial) 0).map amounts == some (0,0)

private structure Terms where
  keys : Nat
  energy : Nat
  giveKeys : Nat
  giveEnergy : Nat
  wins : Nat

private def choices : List Terms :=
  [⟨0,0,1,0,0⟩,⟨1,0,0,1,1⟩,⟨0,1,1,0,1⟩,⟨1,1,1,1,2⟩,⟨1,1,0,0,1⟩]

private def trial (t : Terms) : Trial :=
  ⟨[(true,t.keys),(false,t.energy)],[(true,t.giveKeys),(false,t.giveEnergy)],
    ⟨[(true,t.wins),(false,2-t.wins)],by simp; omega⟩⟩

-- Apply each of the eight ticket sequences directly to a pair of counters.
private def play (tickets keys energy : Nat) : List Terms → Bool
  | [] => false
  | t::ts =>
    if t.keys > keys || t.energy > energy then false
    else if tickets % 2 < t.wins then true
    else play (tickets/2) (keys-t.keys+t.giveKeys) (energy-t.energy+t.giveEnergy) ts

private def verify (terms : List Terms) :=
  let steps := terms.map trial
  let counts := List.range 4
  counts.all fun k => counts.all fun e =>
    let s := stock k e
    let chance := fun x y => (((List.range 8).countP fun t => play t x y terms) : Rat) / 8
    let expected := chance k e
    let outcomes := FirstHit.stockOutcomes id (steps.map (·.withPayouts id)) s
    (outcomes.probability fun r => r.status == .hit true) == expected &&
    FirstHit.probabilityWithStock id steps s == expected &&
      (FirstHit.stockDraw id steps s).probability Option.isSome == expected &&
      [0,1/2,3/4,7/8,1].all fun target =>
        let grant := FirstHit.minimumGrant id steps s target
        let need := FirstHit.minimumStock id steps target
        (need.any fun r => r true ≤ k && r false ≤ e) == decide (target ≤ expected) &&
          counts.all fun x => counts.all fun y =>
            (grant.any fun g => g true ≤ x && g false ≤ y) ==
              decide (target ≤ chance (k+x) (e+y))

example : (choices.all fun a => choices.all fun b =>
    choices.all fun c => verify [a,b,c]) = true := by native_decide

-- The last exchange reads a kind absent from all earlier snapshots.
private def longRoute : List (Exchange Nat) :=
  List.replicate 10000 ⟨[(0,1),(1,1)],[(0,1),(1,1)]⟩ ++ [⟨[(2,1)],[]⟩]

example : Exchange.affordablePrefix (fun _ => 1) longRoute = 10001 := by native_decide
example : Exchange.affordablePrefix (fun k => if k == 2 then 0 else 1) longRoute = 10000 := by
  native_decide

private def chest : FirstHit.PayoutAttempt Nat Nat :=
  ⟨[(0,1),(0,1)],⟨[((0,[]),1),((1,[(0,1),(0,1)]),2),((2,[(1,5)]),1),
    ((2,[(0,100)]),0)],by decide⟩⟩

private def bonus : FirstHit.PayoutAttempt Nat Nat :=
  ⟨[(0,2)],⟨[((2,[(1,3)]),1),((0,[(0,1)]),2)],by decide⟩⟩

private def run (n : Nat) (steps : List (FirstHit.PayoutAttempt Nat Nat)) :=
  FirstHit.stockOutcomes (· == 2) steps fun k => if k == 0 then n else 7

private def report (n : Nat) (steps : List (FirstHit.PayoutAttempt Nat Nat)) :=
  ((run n steps).map fun r =>
    (r.status,r.attempts,r.remaining 0,r.remaining 1,r.remaining 2)).entries

#guard report 1 [] == [((.missed,0,1,7,7),1)]
#guard report 1 [chest,bonus] == [((.shortfall,0,1,7,7),1)]
#guard report 2 [chest,bonus] ==
  [((.shortfall,1,0,7,7),3),((.hit 2,2,0,10,7),2),
   ((.missed,2,1,7,7),4),((.hit 2,1,0,12,7),3)]
#guard (run 2 [chest,bonus]).expectation (fun r => r.remaining 1) == 35/4

-- Two distinct miss labels lead to the same next state.
private def repeatable : FirstHit.PayoutAttempt Nat Nat :=
  ⟨[],⟨[((0,[]),1),((1,[]),2)],by decide⟩⟩

#guard report 3 (List.replicate 100 repeatable) == [((.missed,100,3,7,7),1)]
#guard ((Distribution.certain 5).productWith half Prod.mk).entries ==
  [((5,false),1),((5,true),1)]

private def replay (n : Nat) (tickets : List Nat) :=
  FirstHit.replayStock (· == 2) [chest,bonus] (fun k => if k == 0 then n else 7) tickets

private def diagnose (n : Nat) (tickets : List Nat) :=
  match replay n tickets with
  | .error e => some e
  | .ok _ => none

#guard diagnose 2 [] == some (.missing 0)
#guard diagnose 2 [1] == some (.missing 1)
#guard diagnose 2 [4] == some (.invalid 0 4 4)
#guard diagnose 2 [2,3] == some (.invalid 1 3 3)
#guard diagnose 2 [3,0] == some (.extra 1 0)
#guard diagnose 2 [1,2,7] == some (.extra 2 7)
#guard diagnose 2 [0,8] == some (.extra 1 8)
#guard diagnose 1 [4] == some (.extra 0 4)
#guard diagnose 1 [] == none
#guard match replay 2 [1,0] with
  | .ok r => r.drawn == [(1,[(0,1),(0,1)]),(2,[(1,3)])] && r.status == .hit 2 &&
      r.attempts == 2 && r.remaining 0 == 0 && r.remaining 1 == 10
  | .error _ => false

-- Enumerate all twelve pairs of tickets. Only a refund permits a second payment.
private def agrees (n : Nat) :=
  let pairs := (List.range 4).flatMap fun i => (List.range 3).map fun j => (i,j)
  let rows := pairs.filterMap fun (i,j) =>
    let log := if n < 2 then [] else if i == 3 || (i == 0 && n < 4) then [i] else [i,j]
    match replay n log with
    | .error _ => none
    | .ok r => some (r.status,r.attempts,r.remaining 0,r.remaining 1,r.remaining 2)
  let dist := report n [chest,bonus]
  rows.length == 12 && dist.all fun (x,w) =>
    rows.count x * (dist.map Prod.snd).sum == w * 12

#guard (List.range 8).all agrees

example : (match FirstHit.replayStock (· == 2) (List.replicate 10000 chest)
    (fun _ => 2) (List.replicate 10000 1) with
  | .ok r => r.attempts == 10000 && r.remaining 0 == 2 && r.remaining 1 == 2
  | .error _ => false) = true := by native_decide

end GamelibTest.StockAttempt
