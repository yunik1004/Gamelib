import Gamelib.Space.CameraShake.Visibility

open Gamelib Gamelib.CameraRig Gamelib.CameraShake

private def shot : Shot := ⟨{value := 3/2},(1,0)⟩
private def target : Target Nat := ⟨1,⟨1,0,1,2⟩,⟨0,0,5,3⟩⟩
private def bar : Rect := ⟨3,0,2,2⟩

#guard isClear shot [] (Id := Nat) [bar] (0,0)
#guard isClear shot [target] [bar] (0,0)
#guard !isClear shot [target] [bar] (1,0)
#guard !isClear shot [target] [] (-2,0)
#guard isClear shot [target] [⟨0,0,1,3⟩] (0,0)
#guard !isClear shot [target,{target with window.width := 2}] [] (0,0)

-- Compare against the full report across clipping, edge contact and coverage.
#guard (List.range 9).all fun x =>
  (List.range 9).all fun y =>
    let d : Motion.Point := ((x : Int) - 4,(y : Int) - 4)
    let panels := [⟨0,0,0,1⟩,bar,bar]
    isClear shot [target] panels d == (issues shot [target] panels d).isEmpty
