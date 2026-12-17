import Gamelib.Presentation.Captions.Intervals

namespace GamelibTest.CaptionIntervals
open Gamelib

private def rows : List (Caption String) :=
  [⟨2,"B",Window.mk 5 8⟩,⟨1,"A",Window.mk 0 1⟩,⟨2,"C",Window.mk 2 4⟩,
   ⟨2,"D",Window.mk 5 8⟩,⟨4,"E",Window.mk 8 9⟩]

#guard Caption.slots rows 2 == [Window.mk 5 8,Window.mk 2 4,Window.mk 5 8]
#guard Caption.slots rows 3 == []
example (i : Nat) : Caption.slots (rows.map (Caption.map String.length)) i =
    Caption.slots rows i := by simp

-- The actual duration can end earlier than the scheduled slot.
private def playback : List (VoicePool.Voice Bool × Nat) :=
  [(⟨2,true,Window.mk 1 10⟩,5),(⟨1,false,Window.mk 0 1⟩,0)]

private def reports := Caption.timingByBooking rows playback (·.slot.start)
  (·.task) 0 1 (Window.mk 0 9)

#guard reports.map Prod.fst == [2,1,4]
#guard reports.map (·.2.missing) == [[Window.mk 1 2,Window.mk 4 5],[],[]]
#guard reports.map (·.2.outside) == [[Window.mk 7 8],[Window.mk 0 1],[Window.mk 8 9]]
#guard (Caption.TimingRuns.merge reports).outside == [Window.mk 0 1,Window.mk 7 9]

end GamelibTest.CaptionIntervals
