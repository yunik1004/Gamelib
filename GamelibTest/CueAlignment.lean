import Gamelib.Presentation.Feedback.OffsetCount

namespace GamelibTest.CueAlignment
open Gamelib

private def rule (id : Nat) (channel : Bool) : CueRule Nat Bool Nat :=
  ⟨⟨0,id⟩,channel,[0],⟨0,10,by decide⟩,⟨1,2,by decide⟩⟩
private def plan : CuePlan Nat Bool Nat :=
  ⟨⟨[(0,[true,false])]⟩,[rule 1 false,rule 1 true,rule 2 false,rule 2 true]⟩
private def limits := plan.triggerOffsets fun a b =>
  if !a && b then some ⟨-1,2,by decide⟩ else none
private def good : Timeline Nat (Cue Nat Bool Nat) :=
  [⟨9,2,true,0⟩,⟨2,1,false,0⟩,⟨1,1,true,0⟩,⟨7,2,false,0⟩]
private def extra := good ++ [⟨5,1,true,0⟩,⟨10,2,false,0⟩]
#guard plan.acceptsWithOffsets 10 good limits
#guard !plan.acceptsWithOffsets 9 good limits
#guard plan.accepts 10 extra
#guard !plan.acceptsWithOffsets 10 extra limits
#guard plan.offsetIssues extra limits == [.outside 0 ⟨1,4,3⟩]
#guard plan.offsetIssues good.tail limits == []
#guard !plan.acceptsWithOffsets 10 good.tail limits

private def invalid : List CuePlan.Offset :=
  [⟨2,2,⟨0,0,by decide⟩⟩,⟨0,4,⟨0,0,by decide⟩⟩,⟨9,0,⟨0,0,by decide⟩⟩]
#guard plan.offsetIssues extra (limits ++ invalid ++ limits) ==
  [.outside 0 ⟨1,4,3⟩,.invalid 2,.invalid 3,.invalid 4,.outside 5 ⟨1,4,3⟩]
#guard !plan.acceptsWithOffsets 10 good invalid

private def shared := {plan with rules := [rule 1 false, rule 1 false]}
private def only := good.drop 1 |>.take 1
#guard shared.acceptsWithOffsets 10 only (CuePlan.Offset.group [0,1] 0)
#guard shared.offsetIssues only [⟨0,1,⟨1,2,by decide⟩⟩] == [.outside 0 ⟨0,0,0⟩]

example (trace : Timeline Nat (Cue Nat Bool Nat)) (t : Nat) :
    plan.acceptsWithOffsets t trace [] = plan.accepts t trace := by
  simp [CuePlan.acceptsWithOffsets]

#guard plan.offsetIssueCounts extra (limits ++ invalid ++ limits) == [1,0,1,1,1,1,0]
#guard plan.offsetIssueCount extra (limits ++ invalid ++ limits) == 5
#guard plan.offsetIssueCounts [] limits == [0,0]
#guard plan.offsetIssueCount [] invalid == 3
#guard plan.offsetIssueCount good.tail limits == 0
#guard plan.offsetIssueCount extra [] == 0

-- Splitting the recording loses pairs across the boundary, even though
-- splitting the list of offsets preserves totals.
#guard plan.offsetIssueCount good limits + plan.offsetIssueCount (extra.drop 4) limits == 0
#guard plan.offsetIssueCount extra limits == 1

-- Include reverse offsets, negative limits, identical source and target indices,
-- and offsets differing in only one endpoint.
private def casesToTry : List CuePlan.Offset :=
  [⟨0,1,⟨-1,2,by decide⟩⟩, ⟨0,1,⟨-1,3,by decide⟩⟩, ⟨0,1,⟨0,2,by decide⟩⟩,
   ⟨1,0,⟨-3,-1,by decide⟩⟩, ⟨0,0,⟨0,1,by decide⟩⟩, ⟨0,9,⟨0,1,by decide⟩⟩]

private def compareCounts (n : Nat) : Bool :=
  let offsets := (List.range 4).map fun i =>
    casesToTry[n / 6^i % 6]' (by have : casesToTry.length = 6 := rfl; omega)
  let reports := offsets.zipIdx.map fun (o,i) => plan.reportOffset extra o i
  plan.offsetIssueCounts extra offsets == reports.map List.length &&
    plan.offsetIssueCount extra offsets == (plan.offsetIssues extra offsets).length

#guard (List.range 1296).all compareCounts

-- Both rules accept every event. Count self-pairs, duplicate events and repeated offsets.
private def dense : Timeline Nat (Cue Nat Bool Nat) := List.replicate 100000 ⟨2,1,false,0⟩
private def misses : CuePlan.Offset := ⟨0,1,⟨1,2,by decide⟩⟩
#guard shared.offsetIssueCount dense (List.replicate 100000 misses) == 100000^3

end GamelibTest.CueAlignment
