import Gamelib.Time.Settings.Sampling

open Gamelib

private def gain : Timeline Nat Nat := [⟨7,3⟩,⟨0,1⟩,⟨4,5⟩,⟨0,2⟩,⟨4,0⟩]
#guard Timed.sampleValues 8 gain [] == []
#guard Timed.sampleValues 8 [] [4,0,4] == [8,8,8]
#guard Timed.sampleValues 8 gain [0,3,4,4,7,10^60] == [2,2,0,0,3,3]
#guard Timed.sampleValues 8 gain [7,4,0,4,3] == [3,0,2,0,2]
#guard TimeOrder.distinctTicks [7,0,4,0,4] == [0,4,7]

private def muted : Timeline Nat Bool := [⟨7,false⟩,⟨4,false⟩,⟨4,true⟩]
#guard Timed.firstMatch? 8 gain false muted (fun v m => m && v > 0) == none
#guard Timed.firstMatch? 8 gain false muted (fun v m => m && v == 0) == some 4
#guard Timed.combine 8 gain false muted (fun v m => if m then 0 else v) ==
  [⟨0,2⟩,⟨4,0⟩,⟨7,3⟩]

private def longPlayback (n : Nat) : Bool :=
  let ticks := List.range n
  let writes := ticks.map fun t => Timed.mk t (t+1)
  Timed.sampleValues 0 writes ticks == ticks.map (·+1) &&
    Timed.firstDifference? 0 writes 0 writes == none &&
    Timed.combineMany [(0,writes),(1,[])] List.sum == ticks.map fun t => Timed.mk t (t+2)

#guard longPlayback 100000
