import Gamelib.Presentation.Feedback.FirstOffset

namespace GamelibTest.CueFirstOffset
open Gamelib

private abbrev Row := Timed Nat (Cue Unit Bool Unit)
private def rule (channel : Bool) : CueRule Unit Bool Unit :=
  ⟨⟨0,()⟩,channel,[()],⟨0,5,by decide⟩,⟨0,1,by decide⟩⟩
private def plan : CuePlan Unit Bool Unit :=
  ⟨⟨[((),[true,false])]⟩,[rule false,rule true]⟩
private def row (t : Nat) (channel : Bool) : Row := ⟨t,(),channel,()⟩
private def wide : CuePlan.Offset := ⟨0,1,⟨-5,5,by decide⟩⟩
private def tight : CuePlan.Offset := ⟨0,1,⟨-1,2,by decide⟩⟩
private def invalid := {tight with target := 2}

private def trace := [row 3 false,row 2 true,row 5 true,row 0 false,row 1 true]
#guard plan.firstOffsetIssue? trace [wide,tight,invalid] == some (.outside 1 ⟨0,4,-2⟩)
#guard plan.firstOffsetIssue? trace [wide,invalid,tight] == some (.invalid 1)
#guard plan.firstOffsetIssue? [] [tight,{tight with target := 0}] == some (.invalid 1)
#guard plan.firstOffsetIssue? trace [] == none
#guard plan.firstOffsetIssue? [row 2 true] [tight] == none
#guard plan.firstOffsetIssue? [row 3 false] [tight] == none
#guard plan.firstOffsetIssue? [row 5 true,row 4 true,row 0 false] [tight] ==
  some (.outside 0 ⟨2,0,5⟩)

private def traces : Nat → List (List Row)
  | 0 => [[]]
  | n+1 =>
    let tails := traces n
    [row 0 false,row 4 false,row 1 true,row 5 true,row 6 true].flatMap fun a =>
      tails.map (a :: ·)

#guard ((List.range 5).flatMap traces).all fun xs =>
  [[tight],[wide,tight,invalid],[{tight with source := 1,target := 0},tight]].all fun offsets =>
    plan.firstOffsetIssue? xs offsets == (plan.offsetIssues xs offsets).head?

-- The only failing pair uses the last source and the last target.
private def dense :=
  List.replicate 99999 (row 3 false) ++ [row 0 false] ++
    List.replicate 99999 (row 2 true) ++ [row 5 true]

#guard plan.firstOffsetIssue? dense [wide,tight] == some (.outside 1 ⟨99999,199999,5⟩)
#guard plan.firstOffsetIssue? dense [⟨0,1,⟨6,6,by decide⟩⟩] ==
  some (.outside 0 ⟨0,100000,-1⟩)

end GamelibTest.CueFirstOffset
