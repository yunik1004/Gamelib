import Gamelib.Space.Interpolation

namespace GamelibTest.Interpolation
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

private def unitAt (i : Nat) := ScreenBox.ofRect ⟨i%3,i/3,1,1⟩

-- Compare interior samples to integer coordinates on a grid eight times as fine.
private def compare (n : Nat) :=
  let a := n%9
  let b := n/9%9
  let c := n/81
  let m : Tween := ⟨unitAt a,unitAt b⟩
  let fixed : Tween := ⟨unitAt c,unitAt c⟩
  let span := m.overlap fixed
  (List.range' 1 7).all fun i =>
    let x := (8-i)*(a%3) + i*(b%3)
    let y := (8-i)*(a/3) + i*(b/3)
    let box : Rect := ⟨x,y,8,8⟩
    let t := (i : Rat)/8
    (span.any fun s => s.enter < t && t < s.leave) ==
      box.overlaps ⟨8*(c%3),8*(c/3),8,8⟩

#guard (List.range 729).all compare

-- A short crossing can fit between all seven samples.
private def flick : Tween := ⟨⟨0,0,1,1⟩,⟨10000,0,10001,1⟩⟩
#guard ((flick.overlap (.fixed ⟨2,0,1,1⟩)).map fun s =>
  (s.enter,s.leave)) == some (1/10000,3/10000)

end GamelibTest.Interpolation
