import Gamelib.Presentation.RGB
import Gamelib.Presentation.Sequence

namespace GamelibTest.Presentation
open Gamelib

private def art : Asset Nat RGB := ⟨1,"base",⟨0,1,2⟩⟩
#guard (art.variant 2 (fun c => {c with red := 3})).content == ⟨3,1,2⟩
#guard art.content.red == 0

private def sequence : Sequence Nat Nat := ⟨[(1,2),(2,0)],3⟩
private def cues := sequence.fromTime 5
#guard cues.map Timed.atTime == [5,7,7]
#guard (cues.expand (fun v => [⟨3-v,v⟩])).map Timed.event == [1,3,2]
#guard (Sequence.mk [] "end").fromTime (7 : Nat) == [⟨7,"end"⟩]
#guard (Sequence.mk [(1,0),(2,0)] 3 : Sequence Nat Nat).animation.frames ==
  [⟨0,1⟩,⟨0,2⟩,⟨0,3⟩]

-- Signed durations can move the clock backward. Emission must not sort the frames.
#guard (Sequence.mk [(1,2),(2,-3),(3,0)] 4 : Sequence Int Nat).fromTime 5 ==
  [⟨5,1⟩,⟨7,2⟩,⟨4,3⟩,⟨4,4⟩]

-- Each pair takes three ticks. Include the terminal frame in the comparison.
#guard let segments := (List.range 200000).map fun i => (i, if i % 2 == 0 then 0 else 3)
  let track : Sequence Nat Nat := ⟨segments,200000⟩
  track.fromTime 11 == (List.range 200001).map (fun i => ⟨11 + i / 2 * 3,i⟩)

end GamelibTest.Presentation
