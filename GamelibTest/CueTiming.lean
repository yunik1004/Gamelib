import Gamelib.Presentation.Feedback.Timing

namespace GamelibTest.CueTiming
open Gamelib

private def rule : CueRule Nat String Nat :=
  ⟨⟨10,3⟩,"audio",[1,4,4],⟨2,5,by decide⟩,⟨1,1,by decide⟩⟩

private def sound (tick : Nat) : Timed Nat (Cue Nat String Nat) :=
  ⟨tick,⟨3,"audio",4⟩⟩

#guard rule.timing? (sound 8) == some (.early 4)
#guard rule.timing? (sound 11) == some (.early 1)
#guard rule.timing? (sound 12) == some .onTime
#guard rule.timing? (sound 15) == some .onTime
#guard rule.timing? (sound 16) == some (.late 1)
#guard rule.timing? ⟨12,3,"audio",1⟩ == some .onTime
#guard rule.timing? ⟨12,3,"audio",2⟩ == none
#guard rule.timing? ⟨12,3,"hud",4⟩ == none
#guard rule.timing? ⟨12,4,"audio",4⟩ == none
#guard ({rule with variants := []}).timing? (sound 12) == none

private def immediate := {rule with delay := ⟨0,0,by decide⟩}
#guard immediate.timing? (sound 9) == some (.early 1)
#guard immediate.timing? (sound 10) == some .onTime
#guard immediate.timing? (sound 11) == some (.late 1)

private def trace := [sound 17,⟨12,3,"hud",4⟩,sound 13,sound 13,sound 0]
#guard rule.timings [] == []
#guard rule.timings trace == [(0,.late 2),(2,.onTime),(3,.onTime),(4,.early 12)]
#guard !rule.satisfied trace
#guard rule.satisfied [sound 12,sound 16]

end GamelibTest.CueTiming
