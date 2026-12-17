import Gamelib.Time.TickGrid.Rate

namespace GamelibTest.TickGrid
open Gamelib

private def grid : Gamelib.TickGrid := { origin := -1/3, rate := 3/2 }

#guard grid.timeAt 0 == -1/3
#guard grid.timeAt 1 == 1/3
#guard grid.timeAt 3 == 5/3
#guard grid.tick? (-1/3) == some 0
#guard grid.tick? (-1) == none
#guard grid.tick? 0 == none
#guard grid.tick? (5/3) == some 3
#guard grid.tick? (5/3 + 1/1000000) == none
#guard grid.tick? (grid.timeAt (2^80)) == some (2^80)

private def hits : Timeline Rat Nat :=
  [⟨-1/3,0⟩,⟨1/3,2⟩,⟨1/3,1⟩,⟨1/3,1⟩,⟨5/3,3⟩]
private def ticks : Timeline Nat Nat := [⟨0,0⟩,⟨1,2⟩,⟨1,1⟩,⟨1,1⟩,⟨3,3⟩]

#guard grid.times ticks == hits
#guard grid.ticks? hits == some ticks
#guard grid.ticks? hits.reverse == some ticks.reverse
#guard (grid.ticks? (hits ++ [⟨2,4⟩])).isNone
#guard (grid.ticks? (hits ++ [⟨-1,4⟩])).isNone
#guard grid.frame? (5/3) hits == some (3,ticks)
#guard (grid.frame? (5/3) hits.reverse).isNone
#guard (grid.frame? (5/3) (hits ++ [⟨1,4⟩])).isNone
#guard (grid.frame? (5/3) [⟨0,1⟩]).isNone
#guard (grid.frame? (5/3) [⟨-1,1⟩]).isNone
#guard (grid.frame? 1 hits).isNone
#guard grid.frame? (-1/3) [⟨-1/3,1⟩,⟨-1/3,0⟩] == some (0,[⟨0,1⟩,⟨0,0⟩])

private def empty : Timeline Rat Nat := []
#guard grid.ticks? empty == some []
#guard grid.frame? 1 empty == some (2,[])
#guard grid.frame? (-1/3) empty == some (0,[])
#guard (grid.frame? (-1) empty).isNone
#guard (grid.frame? 0 empty).isNone

-- Construct absolute times independently of timeAt and check every tick.
private def large (n : Nat) : Bool :=
  let clock : Gamelib.TickGrid := { origin := 1/3, rate := 3/2 }
  let stamp := fun (i : Nat) => ((2*i+1 : Nat) : Rat) / 3
  let ids := List.range n
  let events := ids.map fun i => Timed.mk (stamp i) i
  let expected := ids.map fun i => Timed.mk i i
  clock.frame? (stamp n) events == some (n,expected)

#guard large 100000

#guard TickGrid.minimumRate? (-1/7) [] == some 1
#guard TickGrid.fit? (1/7) [] == some (TickGrid.ofNat (1/7) 1)
#guard TickGrid.minimumRate? (1/7) [1/7,8/7,1/7] == some 1
#guard TickGrid.minimumRate? (1/7) [1/2,1/2] == some 14
#guard TickGrid.minimumRate? (-1/3) [1/6,1/3,1/6] == some 6
#guard TickGrid.minimumRate? (1/7) [1,1/2,0,1/3] == none
#guard TickGrid.fit? (-1/3) [-1/2,1] == none

-- One video frame lasts 1001/30000 seconds and one audio sample lasts 1/48000.
private def media : List Rat := [0,1/48000,1001/30000]
#guard TickGrid.minimumRate? 0 media == some 240000
#guard (TickGrid.fit? 0 media).any fun clock =>
  clock == TickGrid.ofNat 0 240000 &&
    media.map clock.tick? == [some 0,some 5,some 8008]

#guard TickGrid.minimumRateWithin? 0 media 240000 == some 240000
#guard TickGrid.minimumRateWithin? 0 media 239999 == none
#guard TickGrid.minimumRateWithin? 0 media 240001 == some 240000
#guard TickGrid.minimumRateWithin? 0 [] 0 == none
#guard TickGrid.minimumRateWithin? 0 [] 1 == some 1
#guard TickGrid.minimumRateWithin? 0 [0] 0 == none
#guard TickGrid.minimumRateWithin? (1/7) [1/7,0] 100 == none

-- Every nonnegative offset below fits at rate 12 and spans at most one
-- time unit. Enumerate each candidate's tick times in increasing rate order.
private def brute (origin : Rat) (times : List Rat) : Option Nat := do
  let i ← (List.range 12).find? fun i =>
    let clock := TickGrid.ofNat origin (i+1) (Nat.succ_pos i)
    let stamps := (List.range (i+2)).map clock.timeAt
    times.all stamps.contains
  return i+1

private def offsets : List Rat := [-1/2,0,1/4,1/3,1/2,2/3,1]
#guard ([-1/7,0,2/5] : List Rat).all fun origin =>
  offsets.all fun a => offsets.all fun b => offsets.all fun c =>
    let times := [origin+a,origin+b,origin+c]
    let expected := brute origin times
    TickGrid.minimumRate? origin times == expected &&
      (List.range 14).all fun limit =>
        TickGrid.minimumRateWithin? origin times limit == expected.filter (· ≤ limit)

private def manyTimes := (List.range 100000).map fun (i : Nat) => (i : Rat) / 60
#guard TickGrid.minimumRate? 0 (manyTimes ++ [1/7]) == some 420
#guard TickGrid.fit? 0 (manyTimes ++ [-1/7]) == none
#guard TickGrid.minimumRateWithin? 0 (manyTimes ++ [1/7]) 420 == some 420

-- The first twelve denominators require 27720 ticks. Adding 13 exceeds
-- the limit, so the scan can skip the rest of the growing common multiple.
private def reciprocals := (List.range 100000).map fun (i : Nat) => 1 / ((i+1 : Nat) : Rat)
#guard TickGrid.minimumRateWithin? 0 (reciprocals.take 12) 48000 == some 27720
#guard TickGrid.minimumRateWithin? 0 reciprocals 48000 == none

end GamelibTest.TickGrid
