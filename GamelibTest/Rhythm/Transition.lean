import Gamelib.Interaction.Rhythm.Transition

namespace GamelibTest.Rhythm.Transition
open Gamelib

private def base : Tempo := { bpm := 120, ticksPerMinute := 60000 }
private def chart := (base.toMap.change 4 60).change 6 240
private def bars : BeatGrid := {step := 4}
private def triplets : BeatGrid := {step := 1/3}
private def fast : Tempo := {bpm := 120,ticksPerMinute := 60,origin := -1}
private def request := TransitionRule.during [Window.mk 3900 4101]
private def cut := TransitionRule.during [Window.mk 2001 4501]
private def duration : Interval Nat := ⟨300,400,by decide⟩

#guard cut.earliestOnGrid? bars chart 0 4500 == some 4500
#guard cut.earliestOnGrid? bars chart 0 4499 == none
#guard cut.earliestOnGrid? bars chart 4500 4499 == none
#guard request.bufferedOnGrid? cut duration bars chart 2000 4500 99 == none
#guard request.bufferedOnGrid? cut duration bars chart 2000 4500 100 == some ⟨4100,4500⟩
#guard request.bufferedOnGrid? cut duration bars chart 2000 4500 150 == some ⟨4050,4500⟩
#guard request.bufferedOnGrid? cut duration bars chart 2000 4499 150 == none
#guard (TransitionRule.all []).earliestOnGrid? bars base.toMap (10^30+1) (10^30+2000) ==
  some (10^30+2000)
#guard (TransitionRule.during [Window.mk 1 2]).earliestOnGrid? triplets fast.toMap 0 3 == some 1
#guard (TransitionRule.during [Window.mk 0 1]).earliestOnGrid? triplets fast.toMap 0 0 == some 0

private def shortSong : Tempo := {bpm := 120,ticksPerMinute := 240}
private def shortMap := shortSong.toMap.change 2 240
private def pulse : BeatGrid := {step := 1}
private def allowed (mask : Nat) := TransitionRule.during <|
  ((List.range 4).filter mask.testBit).map fun t => ⟨t,t+1,by omega⟩

-- Beats fall at 0, 2, 4, 5 and 6. Try every allowed request and every duration.
private def comparePlans (n : Nat) :=
  let starts := allowed (n%16)
  let beats : List Nat := [0,2,4,5,6]
  let enabled := (beats.zipIdx.filter fun p => (n/16%32).testBit p.2).map Prod.fst
  let cuts := TransitionRule.during <|
    (1 :: 3 :: enabled).map fun t => ⟨t,t+1,by omega⟩
  let expected := fun hold : Nat => beats.findSome? fun t =>
    ((List.range 4).find? fun r => starts.test r && cuts.test t &&
      [1,2,3].all fun d => r+d ≤ t && t ≤ r+d+hold).map fun r => TransitionRule.Plan.mk r t
  let times : Interval Nat := ⟨1,3,by decide⟩
  let waits := List.range 7
  (waits.all fun hold => starts.bufferedOnGrid? cuts times pulse shortMap 0 6 hold ==
    expected hold) &&
    starts.minimumHoldOnGrid? cuts times pulse shortMap 0 6 ==
      waits.findSome? fun hold => (expected hold).map (Prod.mk hold)

#guard (List.range 512).all comparePlans

private def twoStarts := TransitionRule.during [Window.mk 1000 1001,Window.mk 4100 4101]
private def anyCut := TransitionRule.all []

-- A later cut can require a smaller buffer.
#guard twoStarts.bufferedOnGrid? anyCut duration bars chart 2000 4500 700 == some ⟨1000,2000⟩
#guard twoStarts.minimumHoldOnGrid? anyCut duration bars chart 2000 4500 == some (100,⟨4100,4500⟩)
#guard twoStarts.minimumHoldOnGrid? anyCut duration bars chart 2000 4499 == some (700,⟨1000,2000⟩)
#guard request.minimumHoldOnGrid? cut duration bars chart 2000 4499 == none
#guard request.minimumHoldOnGrid? cut duration bars chart 4501 4500 == none
#guard anyCut.minimumHoldOnGrid? anyCut ⟨0,0,by decide⟩ triplets fast.toMap 0 0 ==
  some (0,⟨0,0⟩)
#guard anyCut.minimumHoldOnGrid? anyCut duration bars chart 2000 4500 ==
  some (100,⟨1600,2000⟩)
#guard (TransitionRule.during [Window.mk 0 1]).minimumHoldOnGrid? anyCut
  ⟨0,0,by decide⟩ bars base.toMap (10^30) (10^30) == some (10^30,⟨0,10^30⟩)

end GamelibTest.Rhythm.Transition
