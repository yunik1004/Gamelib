import Gamelib.Space.CameraRoute.Check

namespace GamelibTest.CameraPath
open Gamelib Gamelib.CameraRig

private def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
private def subject : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
private def panel : Rect := ⟨4,1,1,3⟩
private def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
private def start := shot 0 2
private def finish := shot 8 2
private def covered := shot 4 2
private def check := rig.checkPath [subject] [panel] {}

#guard check start start []
#guard !check start finish []
#guard !check covered covered []
#guard !check covered finish [finish]
#guard !check start covered [covered]
#guard !check start finish [covered,finish]

-- Both endpoints are clear, but a straight pan hides the subject halfway through.
#guard check finish finish []
#guard !check start finish [finish]
#guard check start finish [shot 2 0,shot 6 0,finish]
#guard !check start finish [shot 2 0,shot 6 0]
#guard !check start finish [shot 2 0,shot 6 0,finish,shot 6 0]

-- The middle shot has world origin (4,2). Both legs use the full pan and zoom budgets.
private def mid : Shot := ⟨{value := 3/2},(12,6)⟩
private def limits : CameraLimits := {pan := some 4, zoomChange := some (1/2)}
#guard rig.checkPath [subject] [] limits start finish [mid,finish]
#guard !rig.checkPath [subject] [] {limits with pan := some (15/4)} start finish [mid,finish]
#guard !rig.checkPath [subject] [] {limits with zoomChange := some (1/3)} start finish [mid,finish]

example : rig.SafePath [subject] [] limits finish start [mid,finish] := by
  apply (rig.checkPath_iff [subject] [] limits start finish [mid,finish]).mp
  decide +kernel

-- A long hold still has to satisfy the last transition.
private def hold := List.replicate 20000 start
#guard rig.checkPath (Id := Nat) [] [] limits start start hold
#guard !rig.checkPath (Id := Nat) [] [] limits start finish (hold ++ [finish])

end GamelibTest.CameraPath
