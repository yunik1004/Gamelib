import Gamelib.Interaction.Layout.Timed.Geometry
import Gamelib.Interaction.Layout.Moving.Geometry

namespace GamelibTest.LayoutGeometry
open Gamelib

#guard_msgs (drop info) in
#check_failure Gamelib.Assignment.checkChoices
#guard_msgs (drop info) in
#check_failure Gamelib.LayoutScan.check

private def item : Booking Unit Unit := ⟨(),(),Window.mk 3 6⟩
private def next := {item with slot := Window.mk 6 7}

-- Geometry accepts a safe frame even when no options are listed.
private def fixed : TimedLayout Unit Unit Nat where
  safe := ⟨0,0,2,2⟩
  options _ := []
  frame _ x := ⟨x,0,1,1⟩

private def path : MovingLayout Unit Unit Nat where
  safe := fixed.safe
  options := fixed.options
  path _ x := {first := ⟨0,(x,0)⟩, rest := []}
  frame _ _ p := ⟨p.1,p.2,1,1⟩

#guard fixed.fits (item,1) && path.fits (item,1)
#guard !fixed.fits (item,2) && !path.fits (item,2)
#guard fixed.clear (item,0) (next,0) && path.clear (item,0) (next,0)
#guard !fixed.clear (item,0) (item,0) && !path.clear (item,0) (item,0)

end GamelibTest.LayoutGeometry
