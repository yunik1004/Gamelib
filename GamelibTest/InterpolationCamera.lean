import Gamelib.Space.Zoom
import Gamelib.Space.Interpolation.Camera

namespace GamelibTest.InterpolationCamera
open Gamelib Gamelib.CameraRig

private def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
private def subject : Target Nat := ⟨7,⟨8,1,1,1⟩,rig.screen⟩
private def panel : Rect := ⟨4,0,1,6⟩
private def first : Shot := ⟨{value := 1},(0,0)⟩
private def last : Shot := ⟨{value := 1},(8,0)⟩
private def zoomed : Shot := ⟨{value := 2},(16,0)⟩

private def times (a b : Shot) (r : Rect) :=
  (a.obstructions b [subject] [r]).map fun o => (o.span.enter,o.span.leave)

#guard rig.trackZoom [subject] [panel] first 1 [first.zoom] == some first
#guard rig.trackZoom [subject] [panel] last 1 [last.zoom] == some last
#guard rig.trackZoom [subject] [panel] zoomed 2 [zoomed.zoom] == some zoomed
#guard first.check rig [subject] [panel]
#guard last.check rig [subject] [panel]
#guard !rig.checkTransition first last [subject] [panel]
#guard !rig.checkTransition first zoomed [subject] [panel]
#guard rig.checkTransition first last [subject] [{panel with y := 2}]
#guard !rig.checkTransition first {last with origin := (11,0)} [] (Id := Nat) []
#guard !rig.checkTransition first last [{subject with window.x := 1}] []
#guard !rig.checkTransition first first [subject] [rig.screen]
#guard times first last panel == [(3/8,5/8)]
#guard times first zoomed panel == [(3/8,5/7)]
#guard times zoomed first panel == [(2/7,5/8)]
#guard times first last {panel with width := 0} == []
#guard times first last {panel with y := 2} == []
#guard times first first panel == []
#guard times first first rig.screen == [(0,1)]
#guard times first last {panel with x := 8} == [(0,1/8)]
#guard times first last {panel with x := 0} == [(7/8,1)]
#guard first.obstructions last [] (Id := Nat) [panel] == []
#guard first.obstructions last [subject] [] == []
#guard ((first.obstructions last [subject] [panel,{panel with x := 6}]).map
  fun o => (o.target.id,o.overlay.x,o.span.witness)) == [(7,4,1/2),(7,6,1/4)]

-- Compare the short-circuit check with the complete report for each pair of panels.
private def agrees (n : Nat) :=
  let panels := [{panel with x := n % 11},{panel with x := n / 11, y := 2}]
  let subjects := [subject,{subject with id := 8}]
  [first,last,zoomed].all fun stop =>
    rig.checkTransition first stop subjects panels ==
      (first.check rig subjects panels && stop.check rig subjects panels &&
        (first.obstructions stop subjects panels).isEmpty)

#guard (List.range 121).all agrees

end GamelibTest.InterpolationCamera
