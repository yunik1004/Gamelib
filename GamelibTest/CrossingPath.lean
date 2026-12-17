import Gamelib.Space.Crossing.Path
import Gamelib.Time.TickGrid
import Gamelib.Time.TimeTrial.Step

namespace GamelibTest.CrossingPath
open Gamelib

private def gate : Crossing.Gate Nat := ⟨1,(-1,0),(1,0),2⟩
private def gates := [gate, { gate with event := 2, priority := 1 }]
private def start : Crossing.Sample := ⟨-1/2,(0,-1)⟩
private def rest : List Crossing.Sample :=
  [⟨1/2,(0,0)⟩,⟨5/2,(0,0)⟩,⟨3,(0,2)⟩,⟨4,(0,-1)⟩,⟨13/2,(0,2)⟩,⟨7,(0,-1)⟩]

private def pairAt (t : Rat) : Timeline Rat Nat := [⟨t,2⟩,⟨t,1⟩]

-- The mover waits on the line, heads back, then crosses again.
#guard Crossing.reach.sweepPath start [] gates == some []
#guard Crossing.reach.sweepPath start rest gates == some (pairAt (1/2) ++ pairAt (29/6))
#guard Crossing.exceed.sweepPath start rest gates == some (pairAt (5/2) ++ pairAt (29/6))
#guard Crossing.reach.sweepPath start rest gates (some (29/6)) == some (pairAt (1/2))
#guard Crossing.exceed.sweepPath start rest gates (some (5/2)) == some []
#guard Crossing.reach.sweepPath start rest gates (some (-1)) == some []

-- Arrival and departure at a shared sample must produce only one hit.
private def straight : List Crossing.Sample := [⟨1/2,(0,0)⟩,⟨3/2,(0,1)⟩]
#guard [Crossing.reach,Crossing.exceed].all fun mode =>
  mode.sweepPath start straight gates == some (pairAt (1/2)) &&
  mode.sweepPath start (straight.drop 1) gates == some (pairAt (1/2))

-- The direct chord hits the gate. Both legs of this detour miss it.
#guard Crossing.reach.sweepPath start [⟨0,(4,0)⟩,⟨1,(0,1)⟩] gates == some []

#guard (Crossing.reach.sweepPath start [start] gates).isNone
#guard (Crossing.exceed.sweepPath start [⟨-1,(0,1)⟩] gates).isNone
#guard (Crossing.reach.sweepPath start (rest ++ [⟨7,(0,0)⟩]) gates (some 1)).isNone
#guard (Crossing.exceed.sweepPath start (rest ++ [⟨6,(0,0)⟩]) gates (some 1)).isNone
#guard (Crossing.reach.sweepPath start [start] ([] : List (Crossing.Gate Nat))).isNone

private def splitAtSample (mode : Crossing) (cutoff : Option Rat) (n : Nat) : Bool := Id.run do
  let some pivot := (start :: rest)[n]? | return false
  let some left := mode.sweepPath start (rest.take n) gates cutoff | return false
  let some right := mode.sweepPath pivot (rest.drop n) gates cutoff | return false
  return mode.sweepPath start rest gates cutoff == some (left ++ right)

#guard [Crossing.reach,Crossing.exceed].all fun mode =>
  [none,some 0,some (1/2),some (5/2),some (29/6),some 7].all fun cutoff =>
    (List.range (rest.length+1)).all (splitAtSample mode cutoff)

-- Each round trip hits the gate once at an odd timestamp.
private def longPath (n : Nat) : Bool :=
  let rounds := List.range n
  let samples : List Crossing.Sample := rounds.flatMap fun i =>
    let t : Rat := (4*i : Nat)
    [⟨t+2,(0,1)⟩,⟨t+4,(0,-1)⟩]
  let expected : Timeline Rat Nat := rounds.map fun i => ⟨(4*i+1 : Nat),1⟩
  Crossing.reach.sweepPath ⟨0,(0,-1)⟩ samples [gate] == some expected

#guard longPath 10000

-- At six ticks per time unit this frame runs for 45 ticks. Each lap ends
-- at a shared gate where the checkpoint must precede the finish.
private def race (samples : List Crossing.Sample) (cutoff : Option Rat) :
    Option (TimeTrial.State Nat) := do
  let trial : TimeTrial Nat := { gates := [1], laps := 2 }
  let lines : List (Crossing.Gate (TimeTrial.Mark Nat)) :=
    [⟨.finish,gate.a,gate.b,1⟩,⟨.gate 1,gate.a,gate.b,0⟩]
  let hits ← Crossing.reach.sweepPath start samples lines cutoff
  let grid : TickGrid := { origin := start.atTime, rate := 6 }
  let stop := (samples.getLast?.getD start).atTime
  let (duration,ticks) ← grid.frame? stop hits
  trial.start.advance duration ticks

#guard race rest none == some ⟨[],0,[26,6]⟩
#guard race rest (some (29/6)) == some ⟨[.gate 1,.finish],39,[6]⟩
#guard (race (rest ++ [⟨7,(0,1)⟩]) (some 5)).isNone
#guard (race [⟨0,(0,1)⟩] none).isNone

end GamelibTest.CrossingPath
