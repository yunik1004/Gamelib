import Gamelib.Interaction.Access
import Gamelib.Verification.Search

namespace GamelibTest.Access
open Gamelib

private def menu : Panel Nat Bool Bool Nat where
  viewport := ⟨0,0,100,100⟩
  widgets := [
    { id := 0, frame := ⟨0,0,30,30⟩, handle := fun key _ => if key then some 7 else none },
    { id := 1, frame := ⟨30,0,30,30⟩, enabled := (!·), handle := fun _ _ => some 8 },
    { id := 2, frame := ⟨60,0,30,30⟩, handle := fun _ _ => some 9 },
    { id := 3, frame := ⟨0,0,30,30⟩, visible := id, enabled := fun _ => false,
      handle := fun _ _ => none }]
private def confirm : Target Nat Bool Nat := ⟨0,true,(12,12),7⟩
#guard menu.diagnose false confirm == none
#guard menu.diagnose true confirm == some (.blocked 3)
#guard menu.diagnose false { confirm with point := (100,12) } == some .outside
#guard menu.diagnose false { confirm with point := (90,12) } == some .uncovered
#guard menu.diagnose false { confirm with control := false } == some .unbound
#guard menu.diagnose false { confirm with expected := 8 } == some .wrongAction
#guard menu.diagnose true ⟨1,true,(31,1),8⟩ == some .disabled
#guard menu.unnamed false (fun n => if n == 2 then " " else "label") == [2]

private def moves : Transitions Nat Bool := [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,false,0⟩]
#guard (menu.focusAudit false moves 0 [2]).stranded == []
#guard (menu.focusAudit true moves 0 [2]).unreachable == [2]
#guard (menu.focusAudit true moves 0 [2]).stranded == [0]

-- A blocked first binding cannot reveal a shadowed target.
#guard (menu.focusAudit true (moves ++ [Edge.mk 0 true 2]) 0 [2]).unreachable == [2]

#guard (menu.focusAudit false (moves ++ [Edge.mk 0 true 2]) 0 [2]).collisions == [(0,true)]

private def ui : Gamelib.System Bool Bool Unit := ⟨false, fun _ visible => some ⟨visible,[]⟩⟩
#guard (ui.violation [false,true] 1 [menu.accessible (fun _ => [confirm])]).map
  Trace.actions == some [true]

end GamelibTest.Access
