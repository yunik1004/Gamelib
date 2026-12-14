import Gamelib.Presentation.Attribution
import Gamelib.Presentation.Feedback

namespace GamelibTest.CuePlan
open Gamelib

private def sound : CueRule Nat Bool Nat :=
  ⟨⟨100,7⟩,true,[0,1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
private def flash := {sound with channel := false,variants := [2]}
private def plan : Gamelib.CuePlan Nat Bool Nat :=
  ⟨⟨[(0,[true]),(1,[true]),(2,[false])]⟩,[sound,flash]⟩
private def good : Timeline Nat (Cue Nat Bool Nat) := [⟨100,7,true,1⟩,⟨105,7,false,2⟩]
private def extra := good ++ [⟨106,7,true,1⟩]
#guard sound.satisfied extra && flash.satisfied extra
#guard plan.accepts 105 good
#guard plan.issues 105 good == []
#guard !plan.accepts 106 extra
#guard plan.issues 106 extra == [.unexpected 2]
#guard plan.issues 104 good == [.unfinished 0 105,.unfinished 1 105,.future 1]
#guard plan.issues 105 good.tail == [.count 0 0]
#guard plan.issues 105 (good ++ good) == [.count 0 2,.count 1 2]
#guard plan.issues 105 (good ++ [⟨100,7,true,2⟩]) == [.binding 2 .wrongChannel,.unexpected 2]
private def bad := {plan with rules := [{sound with variants := [1,4]},flash]}
#guard bad.issues 105 good == [.variant 0 4 .missing]
#guard !bad.accepts 105 good
#guard ({plan with rules := [{sound with variants := []}]}).issues 105 [] ==
  [.noVariants 0,.count 0 0]

private def twice := {plan with rules := [sound,sound]}
private def single := good.take 1
#guard twice.accepts 105 single
#guard match twice.assign 105 single with
  | .ok (.shortage [0,1]) => true
  | _ => false
#guard match twice.assign 105 (single ++ single) with
  | .ok (.assigned [0,1]) => true
  | _ => false
#guard match twice.assign 105 (single ++ single ++ single) with
  | .ok (.overload [0,1]) => true
  | _ => false

private def overlapping := {plan with rules := [sound,{sound with trigger := ⟨102,7⟩}]}
private def reversed : Timeline Nat (Cue Nat Bool Nat) := [⟨103,7,true,1⟩,⟨101,7,true,0⟩]
#guard match overlapping.assign 107 reversed with
  | .ok (.assigned [1,0]) => true
  | _ => false
#guard match overlapping.assign 106 reversed with
  | .error [.unfinished 1 107] => true
  | _ => false
#guard match bad.assign 105 good with
  | .error [.variant 0 4 .missing] => true
  | _ => false
#guard match plan.assign 106 extra with
  | .error [.unexpected 2] => true
  | _ => false

private def forbidden := {sound with count := ⟨0,0,by decide⟩,variants := [1]}
#guard match ({plan with rules := [sound,forbidden]}).assign 105 single with
  | .error [.count 1 1] => true
  | _ => false

end GamelibTest.CuePlan
