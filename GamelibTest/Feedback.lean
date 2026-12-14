import Gamelib.Presentation.Feedback
import Gamelib.Time.Schedule

namespace GamelibTest.Feedback
open Gamelib

private def catalog : Catalog Nat Bool :=
  ⟨[(0,[true]),(1,[false,true]),(2,[false]),(2,[true])]⟩
#guard catalog.issue 0 true == none
#guard catalog.issue 0 false == some .wrongChannel
#guard catalog.issue 1 false == none
#guard catalog.issue 2 true == some .ambiguous
#guard catalog.issue 3 false == some .missing

private def once : CueRule Nat Bool Nat :=
  ⟨⟨100,7⟩, true, [0,1], ⟨0,5,by decide⟩, ⟨1,1,by decide⟩⟩
private def mute := { once with count := ⟨0,0,by decide⟩ }
#guard once.conflicts mute
private def broad := { mute with variants := [1,2,0], delay := ⟨0,9,by decide⟩ }
#guard broad.conflicts once && once.conflicts broad
#guard !once.conflicts { broad with variants := [1,2] }
#guard !once.conflicts { broad with delay := ⟨1,9,by decide⟩ }
#guard !once.conflicts { mute with channel := false }
#guard !once.conflicts { mute with count := ⟨0,1,by decide⟩ }
#guard once.satisfied [⟨100,7,true,0⟩]
#guard once.satisfied [⟨105,7,true,1⟩]
#guard !once.satisfied [⟨100,7,true,0⟩,⟨105,7,true,1⟩]
#guard mute.satisfied [⟨99,7,true,0⟩,⟨106,7,true,0⟩,⟨100,8,true,0⟩,
  ⟨100,7,false,0⟩,⟨100,7,true,2⟩]
#guard Audio.loopFits 5 0 5
#guard !Audio.loopFits 5 5 5
#guard !Audio.loopFits 5 0 6
#guard !Audio.loopFits 5 3 2
#guard textFits String.length 2 "🎲A"
#guard !textFits String.utf8ByteSize 2 "🎲A"

private def quota : Quota := ⟨3,⟨1,3,by decide⟩,by decide⟩
#guard quota.violations id [false,false] == []
#guard quota.violations id [false,false,true,false,false] == []
private def staggered := [true,false,false,false,false,true]
#guard quota.violations id staggered == [1,2]
#guard quota.blocks id staggered == []
#guard quota.blocks id [true,false,false,false,false,false,false] == [3]
private def hits : Timeline Nat Nat := [⟨80,1⟩,⟨0,1⟩,⟨79,1⟩,⟨0,2⟩,⟨0,1⟩]
#guard (Timeline.debounce id 80 hits).map (fun e => (e.atTime,e.event)) ==
  [(0,1),(0,2),(80,1)]
#guard (Timeline.debounce id 0 hits).length == hits.length

private def clip : Animation Nat Bool := ⟨[⟨0,true⟩,⟨1,true⟩,⟨2,false⟩,⟨3,true⟩]⟩
#guard clip.fits 4 4 && clip.pulses id == 2
#guard !clip.fits 3 4 && !clip.fits 4 3
#guard !(Animation.mk [Timed.mk 0 true,⟨0,false⟩]).fits 2 2
#guard !(Animation.mk [Timed.mk 1 true]).fits 2 1
#guard !(Animation.mk ([] : Timeline Nat Bool)).fits 1 0
end GamelibTest.Feedback
