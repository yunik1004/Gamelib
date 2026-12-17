import Gamelib.Interaction.TapPlan.Repair

namespace GamelibTest.TapRepair
open Gamelib Gamelib.InputCue

private def press (k : Nat) : InputCue Nat :=
  .press { key := k, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
private def rows := [press 0,press 1,press 0,press 1]
private def gap (_ : Nat) := 1
private def cost (i : Nat) := if i == 2 then 3 else 1
private def allRows (_ : Nat) := true

#guard repairSpaced gap allRows cost 1 rows == none
#guard repairSpaced gap allRows cost 2 rows == some [0,3]
#guard repairSpaced gap (· != 0) cost 3 rows == none
#guard repairSpaced gap (· != 0) cost 4 rows == some [2,3]
#guard repairSpaced gap allRows (fun _ => 0) 0 rows == some [2,3]
#guard repairSpaced gap (· > 1) cost 0 (Assignment.removeRows rows [0,3]) == some []
#guard repairSpaced (fun _ => 0) allRows cost 0 rows == some []

private def chart := [press 0,InputCue.rest 0 ⟨2,2,by decide⟩]
private def held (_ : Nat) : Timing := { hold := 1 }
#guard repairSpaced gap allRows cost 0 chart == some []
#guard repairHeld held allRows cost 1 chart == some [1]
#guard repairHeld held (fun _ => false) cost 10 chart == none
#guard repairHeld held allRows cost 0 [] == some []

end GamelibTest.TapRepair
