import Gamelib.Verification.Markov

namespace GamelibTest.Markov
open Gamelib

private def retry : Chain Bool := ⟨[false,true],fun s =>
  if s then .certain true else .percent [(true,25),(false,75)]⟩
#guard retry.hitting id == some [(false,⟨1,some 4⟩),(true,⟨1,some 0⟩)]
#guard retry.stationary == some [(false,0),(true,1)]
#guard retry.invariantLaw (fun s => if s then 1 else 0)
#guard !retry.invariantLaw (fun _ => 1/2)
private def trap : Chain Nat := ⟨[0,1,2],fun s =>
  if s == 0 then .percent [(0,50),(1,10),(2,40),(3,0)] else .certain s⟩
#guard trap.hitting (· == 1) == some [(0,⟨1/5,none⟩),(1,⟨1,some 0⟩),(2,⟨0,none⟩)]
#guard trap.stationary == none
#guard trap.support.valid
#guard trap.byStep 0 (· == 0) 0 == some #[1]
#guard ({trap with states := [0,1,2,2]}).byStep 0 (· == 0) 0 == none
#guard ({trap with states := [0,1]}).byStep 0 (· == 0) 0 == none
#guard trap.byStep 3 (· == 3) 0 == none
#guard ({trap with states := [0,1]}).hitting (· == 1) == none
private def alternating : Chain Bool := ⟨[true,false],fun s => .certain (!s)⟩
#guard alternating.stationary == some [(true,1/2),(false,1/2)]
#guard alternating.hitting id == some [(true,⟨1,some 0⟩),(false,⟨1,some 1⟩)]

#guard retry.byStep false id 3 == some #[0,1/4,7/16,37/64]
#guard alternating.byStep true id 3 == some #[1,1,1,1]
#guard alternating.byStep false id 0 == some #[0]
#guard trap.byStep 8 (· == 1) 1 == none
#guard trap.passage (· == 1) ==
  some [(0,⟨1/5,2,some 2⟩),(1,⟨1,0,some 0⟩),(2,⟨0,0,none⟩)]

-- A repeated destination keeps both weights. State 99 has no positive incoming edge.
private def shuffled : Chain Nat := ⟨[8,2,5],fun s => match s with
  | 5 => .percent [(8,10),(2,60),(99,0),(8,30)]
  | 2 => .certain 5
  | _ => .certain 2⟩
#guard shuffled.byStep 5 (· == 8) 4 == some #[0,2/5,2/5,16/25,16/25]
#guard ({shuffled with states := [5,8,2]}).byStep 5 (· == 8) 4 ==
  shuffled.byStep 5 (· == 8) 4
#guard ({shuffled with states := [2,5]}).byStep 5 (· == 8) 4 == none
#guard shuffled.byStep 8 (· == 8) 2 == some #[1,1,1]

-- Half the runs fail immediately. All successful runs take two steps.
private def fork : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,50),(3,50)]
  | 1 => .certain 2
  | _ => .certain s⟩
#guard ((fork.passage (· == 2)).bind (·.lookup 0)) == some ⟨1/2,3/2,some 2⟩
#guard ((fork.hitting (· == 2)).bind (·.lookup 0)) == some ⟨1/2,none⟩
#guard fork.byStep 0 (· == 2) 3 == some #[0,0,1/2,1/2]
#guard FirstHit.expectedSteps fork.step (· == 2) 0 3 == 5/2
#guard ({fork with states := [0,1,2]}).passage (· == 2) == none
#guard (retry.passage id).any fun xs => xs.lookup false == some ⟨1,4,some 4⟩

-- The game can restart after a loss. Two terminal states share a label.
private def play : Chain Nat := ⟨[0,1,2,3,4],fun s => match s with
  | 0 => .percent [(0,50),(1,10),(2,15),(3,5),(4,20),(5,0)]
  | 2 => .certain 0
  | _ => .certain s⟩
private def finish : Nat → Option Bool
  | 1 | 3 => some true
  | 2 => some false
  | _ => none
private def win (s : Nat) := finish s == some true
private def stopped := play.absorb (fun s => (finish s).isSome)

#guard play.labels finish == [none,some true,some false]
#guard (play.firstOutcome finish).bind (·.lookup 0) ==
  some [(none,2/5),(some true,3/10),(some false,3/10)]
#guard (play.firstOutcome finish).bind (·.lookup 2) ==
  some [(none,0),(some true,0),(some false,1)]
#guard (play.firstOutcome finish).bind (·.lookup 4) ==
  some [(none,1),(some true,0),(some false,0)]
#guard (play.hitting win).bind (·.lookup 0) == some ⟨3/7,none⟩
#guard (stopped.passage win).bind (·.lookup 0) == some ⟨3/10,2,some 2⟩
#guard stopped.byStep 0 win 2 == some #[0,3/20,9/40]
#guard !play.outcomeLaw finish (fun _ a => if a.isNone then 1 else 0)
#guard !play.outcomeLaw finish (fun s a => if finish s == a then 1 else 0)
#guard !play.outcomeLaw finish (fun _ _ => 0)
#guard ({play with states := [0,1,2,3]}).firstOutcome finish == none
#guard ({play with states := [0,1,2,3,4,4]}).firstOutcome finish == none
#guard alternating.firstOutcome (fun _ => (none : Option Bool)) ==
  some [(true,[(none,1)]),(false,[(none,1)])]
#guard alternating.firstOutcome some ==
  some [(true,[(none,0),(some true,1),(some false,0)]),
    (false,[(none,0),(some true,0),(some false,1)])]

-- Every nonempty subset of successors on three states with equal ticket weights.
private def checks (mask : Nat) : Bool := Id.run do
  let nodes := [0,1,2]
  let chain : Chain Nat := ⟨nodes,fun s =>
    let bits := (mask / 7^s) % 7 + 1
    let xs := nodes.map fun t => (t,if bits.testBit t then 1 else 0)
    if h : 0 < (xs.map Prod.snd).sum then ⟨xs,h⟩ else .certain s⟩
  let some table := chain.firstOutcome finish | return false
  for start in nodes do
    let some out := chain.byStep start (· == 2) 3 | return false
    let mean := (out.toList.dropLast.map (fun p => 1 - p)).sum
    if mean != FirstHit.expectedSteps chain.step (· == 2) start 3 then return false
  let frozen := chain.absorb (fun s => (finish s).isSome)
  for a in [true,false] do
    let some hits := frozen.hitting (fun s => finish s == some a) | return false
    for (s,answer) in hits do
      if Chain.outcomeAt table s (some a) != answer.probability then return false
  return true

#guard (List.range 343).all checks
#guard trap.byStep 0 (· == 1) 3 == some #[0,1/10,3/20,7/40]
#guard ({trap with states := [0,1]}).byStep 0 (· == 1) 0 == none
#guard retry.within id 3 false == 37/64
#guard ((alternating.byStep false id 10000).map (·.size)) == some 10001

example (goal : Nat → Bool) (out : Array Rat) (h : play.byStep 0 goal 5 = some out) :
    out[5]? = some (play.within goal 5 0) := play.byStep_get h (Nat.le_refl _)

end GamelibTest.Markov
