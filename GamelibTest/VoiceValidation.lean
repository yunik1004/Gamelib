import Gamelib.Time.Voices.Validation

namespace GamelibTest.VoiceValidation
open Gamelib VoicePool

-- Index zero belongs to another bus. The repeated clip has two distinct voices.
private def clips : List (Booking Bool Nat) :=
  [⟨false,0,⟨1,3,by decide⟩⟩,⟨true,1,⟨0,3,by decide⟩⟩,⟨true,1,⟨0,3,by decide⟩⟩,⟨true,2,⟨2,4,by decide⟩⟩]
private def a : Voice Nat := ⟨1,1,⟨0,3,by decide⟩⟩
private def b : Voice Nat := ⟨2,1,⟨0,3,by decide⟩⟩
private def c : Voice Nat := ⟨3,2,⟨2,4,by decide⟩⟩
private def start : Frame Nat := ⟨0,[b],[a]⟩
private def finish : Frame Nat := ⟨2,[c],[b]⟩
private def check := traceIssue true clips

#guard check [start,finish] == none
#guard check [] == some (.missingFrame 0)
#guard check [start] == some (.missingFrame 2)
#guard check [start,finish,finish] == some (.extraFrame 2)
#guard check [finish,start] == some (.wrongTick 0 2)
#guard check [start,start] == some (.wrongTick 2 0)
#guard check [⟨0,[a],[a]⟩,finish] == some (.accounting 0)
#guard check [⟨0,[{b with task := 0}],[a]⟩,finish] == some (.accounting 0)
#guard check [⟨0,[{b with slot := ⟨0,4,by decide⟩}],[a]⟩,finish] == some (.accounting 0)
#guard check [start,⟨2,[c,a],[b]⟩] == some (.accounting 2)
#guard check [start,⟨2,[c],[]⟩] == some (.accounting 2)
#guard check [⟨0,[b,a],[]⟩,⟨2,[c,b,a],[]⟩] == none
#guard check [⟨0,[],[a,b]⟩,⟨2,[],[c]⟩] == none
#guard traceIssue true ([] : List (Booking Bool Nat)) [] == none

example : Follows (requests true clips) [] (times (requests true clips)) [start,finish] := by
  decide

-- Assign each occurrence to neither list, either one or both at each tick.
-- A survivor must be accounted for again. A rejected voice cannot return.
private def frame (t code : Nat) : Frame Nat :=
  let voices := [a,b,c]
  ⟨t,voices.filter fun v => code.testBit (2*v.index-2),
     voices.filter fun v => code.testBit (2*v.index-1)⟩

private def compareFrames (x y : Nat) : Bool :=
  let first := frame 0 x
  let last := frame 2 y
  let count := fun (f : Frame Nat) v => (f.playing ++ f.lost).count v
  let valid := count first a == 1 && count first b == 1 && count first c == 0 &&
    count last a == first.playing.count a && count last b == first.playing.count b &&
    count last c == 1
  (check [first,last]).isNone == valid

example : ((List.range 64).all fun x => (List.range 64).all (compareFrames x)) = true := by
  native_decide

private def comparePolicy := allocationIssue [start,finish]
#guard comparePolicy [] == some (.trace (.missingFrame 0))
#guard comparePolicy [start,finish,start] == some (.trace (.extraFrame 0))
#guard comparePolicy [start,start] == some (.trace (.wrongTick 2 0))
#guard comparePolicy [start,⟨2,[c],[a]⟩] == some (.trace (.accounting 2))
#guard comparePolicy [start,⟨2,[b,b],[c]⟩] == some (.trace (.accounting 2))
#guard comparePolicy [start,⟨2,[b,c],[]⟩] == some (.playingCount 2 1 2)
#guard comparePolicy [start,⟨2,[],[b,c]⟩] == some (.playingCount 2 1 0)
#guard comparePolicy [start,⟨2,[b],[c]⟩] == some (.selection 2 [3] [2])
#guard comparePolicy [⟨0,[a],[b]⟩] == some (.selection 0 [2] [1])
#guard allocationIssue [⟨0,[a,b],[c,a]⟩] [⟨0,[b,a],[a,c]⟩] == none

-- Classify mismatches from counts of each occurrence, independently of list order.
private def classify (f : Frame Nat) (winner loser : Voice Nat) : Option AllocationIssue :=
  let all := f.playing ++ f.lost
  if all.length != 2 || all.count winner != 1 || all.count loser != 1 then
    some (.trace (.accounting f.tick))
  else if f.playing.length != 1 then some (.playingCount f.tick 1 f.playing.length)
  else if f.playing.contains winner then none
  else some (.selection f.tick [winner.index] [loser.index])

example : ((List.range 64).all fun x => (List.range 64).all fun y =>
    let f := frame 0 x
    let g := frame 2 y
    comparePolicy [f,g] == (classify f b a <|> classify g c b)) = true := by
  native_decide

private def adjacent : List (Booking Unit Nat) := [⟨(),1,⟨0,3,by decide⟩⟩,⟨(),2,⟨3,4,by decide⟩⟩]
private def old : Voice Nat := ⟨0,1,⟨0,3,by decide⟩⟩
private def next : Voice Nat := ⟨1,2,⟨3,4,by decide⟩⟩
#guard traceIssue () adjacent [⟨0,[old],[]⟩,⟨3,[next],[]⟩] == none
#guard traceIssue () adjacent [⟨0,[old],[]⟩,⟨3,[next],[old]⟩] == some (.accounting 3)

end GamelibTest.VoiceValidation
