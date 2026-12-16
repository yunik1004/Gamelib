import Gamelib.Interaction.Rhythm.Resources

namespace GamelibTest.Rhythm.Resources
open Gamelib

private def shortSong : Tempo := {bpm := 120,ticksPerMinute := 240}
private def shortMap := shortSong.toMap.change 2 240
private def pulse : BeatGrid := {step := 1}
private def anyCut := TransitionRule.all []
private def phases : TransitionRule.Resources Nat :=
  { preparing := [3], waiting := [1], playing := [2], playTicks := 2 }
private def occupied (t : Nat) : List (Booking Unit Nat) :=
  [⟨(),4,⟨t,t+1,by omega⟩⟩]
private def cost (k : Nat) := if k == 4 then 3 else k
private def shortPrep : Interval Nat := ⟨1,2,by decide⟩
private def select (limit hi hold : Nat) :=
  phases.planOnGrid? () (occupied 3) ⟨limit,cost⟩ anyCut anyCut shortPrep pulse shortMap 4 hi hold

#guard select 4 4 1 == none
#guard select 4 4 2 == some ⟨1,4⟩
#guard select 4 6 1 == some ⟨4,6⟩
#guard select 6 4 1 == some ⟨2,4⟩
#guard select 2 6 6 == none
#guard phases.minimumHoldOnGrid? () (occupied 3) ⟨4,cost⟩ anyCut anyCut shortPrep pulse
  shortMap 4 4 == some (2,⟨1,4⟩)
#guard phases.minimumHoldOnGrid? () (occupied 3) ⟨4,cost⟩ anyCut anyCut shortPrep pulse
  shortMap 4 6 == some (1,⟨4,6⟩)

-- At the occupied tick, add the cost of the phase active for each duration.
private def expectedPlan (tick limit hi hold : Nat) :=
  [4,5,6].findSome? fun t =>
    ((List.range t).find? fun r => t ≤ hi && 3 ≤ limit &&
      [1,2].all fun d =>
        let extra := if tick < r then 0 else if tick < r+d then 3 else
          if tick < t then 1 else if tick < t+2 then 2 else 0
        r+d ≤ t && t ≤ r+d+hold && 3+extra ≤ limit).map fun r => TransitionRule.Plan.mk r t

private def compareResources (n : Nat) :=
  let tick := n%8
  let limit := n/8%5+2
  let hi := n/40+4
  let pool : Capacity Nat := ⟨limit,cost⟩
  let expected := expectedPlan tick limit hi
  let waits := List.range 7
  (waits.all fun hold =>
    phases.planOnGrid? () (occupied tick) pool anyCut anyCut shortPrep pulse shortMap 4 hi hold ==
      expected hold) &&
    phases.minimumHoldOnGrid? () (occupied tick) pool anyCut anyCut shortPrep pulse shortMap 4 hi ==
      waits.findSome? fun hold => (expected hold).map (Prod.mk hold)

#guard (List.range 120).all compareResources

private def minimumBudget (tick hi hold : Nat) :=
  phases.minimumLimitOnGrid? () (occupied tick) anyCut anyCut shortPrep pulse shortMap 4 hi hold cost

#guard minimumBudget 3 4 0 == none
#guard minimumBudget 3 4 1 == some (6,⟨2,4⟩)
#guard minimumBudget 3 4 2 == some (4,⟨1,4⟩)
#guard minimumBudget 3 6 1 == some (3,⟨4,6⟩)
#guard minimumBudget 5 4 1 == some (5,⟨2,4⟩)
#guard phases.minimumLimitOnGrid? () [] anyCut anyCut shortPrep pulse shortMap 4 6 2
  (fun _ => 0) == some (0,⟨1,4⟩)
#guard phases.minimumLimitOnGrid? () [] anyCut anyCut shortPrep pulse shortMap 4 6 2
  (fun _ => 10^30) == some (10^30,⟨1,4⟩)
#guard phases.minimumLimitOnGrid? () [⟨(),3,Window.mk 2 4⟩] anyCut anyCut shortPrep pulse
  shortMap 4 4 1 cost == some (4,⟨2,4⟩)
#guard phases.minimumLimitOnGrid? () [⟨(),3,Window.mk 2 3⟩] anyCut anyCut shortPrep pulse
  shortMap 4 4 1 cost == some (3,⟨2,4⟩)

-- The scene costs three units and the largest phase costs three more.
#guard (List.range 168).all fun n =>
  let tick := n%8
  let hi := n/8%3+4
  let hold := n/24
  minimumBudget tick hi hold == (List.range 7).findSome? fun limit =>
    (expectedPlan tick limit hi hold).map (Prod.mk limit)

private def frontier (tick hi : Nat) :=
  phases.frontierOnGrid () (occupied tick) anyCut anyCut shortPrep pulse shortMap 4 hi cost

#guard frontier 3 4 == [(1,6),(2,4)]
#guard frontier 3 6 == [(1,3)]
#guard frontier 3 3 == []
#guard phases.frontierOnGrid () [] anyCut anyCut ⟨0,0,by decide⟩ pulse shortMap 0 0
  (fun _ => 0) == [(0,0)]
#guard phases.frontierOnGrid () [] anyCut anyCut shortPrep pulse shortMap 4 6
  (fun _ => 10^30) == [(1,10^30)]

-- Enumerate the whole feasible set, then discard every dominated pair.
private def compareFrontier (n : Nat) :=
  let tick := n%8
  let hi := n/8+4
  let feasible := (List.range 7).flatMap fun w =>
    (List.range 7).filterMap fun limit =>
      (expectedPlan tick limit hi w).map fun _ => (w,limit)
  let minimal := feasible.filter fun p =>
    !(feasible.any fun q => q != p && q.1 ≤ p.1 && q.2 ≤ p.2)
  frontier tick hi == minimal

#guard (List.range 24).all compareFrontier

end GamelibTest.Rhythm.Resources
