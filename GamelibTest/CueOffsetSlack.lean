import Gamelib.Presentation.Feedback.Slack

namespace GamelibTest.CueOffsetSlack
open Gamelib

private def rule (channel : Bool) : CueRule Nat Bool Nat :=
  ⟨⟨0,0⟩,channel,[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
private def plan : CuePlan Nat Bool Nat := ⟨⟨[(1,[true,false])]⟩,[rule false,rule true]⟩
private def trace (a b : Nat) : Timeline Nat (Cue Nat Bool Nat) := [⟨b,0,true,1⟩,⟨a,0,false,1⟩]
private def sync : CuePlan.Offset := ⟨0,1,⟨0,0,by decide⟩⟩
private def exactLag (d : Int) : CuePlan.Offset := {sync with lag := ⟨d,d,by omega⟩}

#guard plan.minimumOffsetSlack? 5 (trace 2 3) [] == some 0
#guard plan.minimumOffsetSlack? 5 (trace 2 3) [sync] == some 1
#guard plan.minimumOffsetSlack? 5 (trace 2 3) [sync,exactLag (-4)] == some 5
#guard plan.minimumOffsetSlack? 5 (trace 2 3) [{sync with source := 1}] == none
#guard plan.minimumOffsetSlack? 5 (trace 2 3) [{sync with target := 2}] == none
#guard plan.minimumOffsetSlack? 4 (trace 2 3) [sync] == none
#guard plan.minimumOffsetSlack? 5 [] [sync] == none
#guard plan.minimumOffsetSlack? 5 (trace 5 0) [exactLag (10^12)] == some (10^12 + 5)
#guard plan.minimumOffsetSlack? 5 (trace 0 5) [exactLag (-(10^12))] == some (10^12 + 5)

private def shared := {plan with rules := [rule false,rule false]}
#guard shared.minimumOffsetSlack? 5 [⟨2,0,false,1⟩] [exactLag 2] == some 2

#guard (List.range 6).all fun a => (List.range 6).all fun b =>
  (List.range 15).all fun i =>
    let os := [exactLag ((i : Int) - 7),sync]
    let expected := (List.range 13).find? fun k =>
      plan.acceptsWithOffsets 5 (trace a b) (os.map (CuePlan.Offset.widen k))
    plan.minimumOffsetSlack? 5 (trace a b) os == expected

end GamelibTest.CueOffsetSlack
