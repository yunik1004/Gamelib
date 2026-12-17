import Gamelib.Time.TrackPeak.Phases

open Gamelib Gamelib.Cadence

private def timing : Timing Nat := ⟨4,fun k => if k = 0 then 1 else 0,by decide⟩
private def bus (k : Nat) := decide (k < 2)
private def duration (k : Nat) := if k = 1 then 0 else 10
private def selected := timing.toMix [1,2,0,0] bus duration true
private def silent := timing.toMix [1] bus duration true

#guard selected.keys == [1,0]
#guard selected.firstActive? == some 1
#guard selected.demand selected.peakTickByPhase == 3
#guard selected.peakCandidates == timing.peakCandidates [1,2,0,0] bus duration true
#guard (List.range 5).map selected.firstDemandByPhase ==
  [some 0,some 1,some 5,some 9,none]
#guard silent.firstActive? == none
#guard silent.firstDemandByPhase 0 == some 0
#guard silent.firstDemandByPhase 1 == none
#guard silent.demand silent.peakTickByPhase == 0

private def longCycles (k : Bool) : Cycle :=
  if k then ⟨8,1000000007,by decide⟩ else ⟨5,1000000009,by decide⟩
private def sparse := Mix.onBus [true,false] longCycles (fun _ => ()) (fun _ => 1) ()

#guard sparse.startCount == 2000000016
#guard sparse.firstDemandByPhase 0 == some 0
#guard sparse.firstDemandByPhase 1 == some 5
#guard sparse.firstDemandByPhase 3 == none

example (t : Nat) : selected.demand t = timing.demand [1,2,0,0] bus duration true t :=
  timing.toMix_demand _ _ _ _ t
