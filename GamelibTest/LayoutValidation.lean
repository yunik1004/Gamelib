import Gamelib.Interaction.Layout.Timed.Validation
import Gamelib.Interaction.Layout.Moving.Validation

namespace GamelibTest.LayoutValidation
open Gamelib

#guard_msgs (drop info) in
#check_failure Gamelib.Assignment.solve
#guard_msgs (drop info) in
#check_failure Gamelib.Assignment.conflict
#guard_msgs (drop info) in
#check_failure Gamelib.TimedLayout.place
#guard_msgs (drop info) in
#check_failure Gamelib.MovingLayout.place

private def item : Booking Unit Unit := ⟨(),(),Window.mk 1 3⟩
private def fixed : TimedLayout Unit Unit Nat where
  safe := ⟨0,0,3,1⟩
  options _ := [2,3,0,2]
  frame _ x := ⟨x,0,1,1⟩

private def path : MovingLayout Unit Unit Nat where
  safe := fixed.safe
  options := fixed.options
  path _ x := {first := ⟨0,(x,0)⟩, rest := []}
  frame _ _ p := ⟨p.1,p.2,1,1⟩

#guard (fixed.choices item).map Prod.snd == [2,0,2]
#guard (path.choices item).map Prod.snd == [2,0,2]
#guard fixed.issues [item,item] [1,3] == [.unavailable 0,.rejected 1]
#guard path.issues [item,item] [1,3] == [.unavailable 0,.rejected 1]
#guard fixed.check [item,item] [2,0] && path.check [item,item] [2,0]

-- Enumeration and membership need no equality instance for the slot type.
example (layout : MovingLayout Unit Unit (Nat → Nat)) (slot : Nat → Nat)
    (listed : slot ∈ layout.options item) (safe : layout.fits (item,slot)) :
    (item,slot) ∈ layout.choices item :=
  (layout.mem_choices item slot).mpr ⟨listed,safe⟩

end GamelibTest.LayoutValidation
