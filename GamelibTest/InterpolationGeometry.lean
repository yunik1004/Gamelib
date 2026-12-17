import Gamelib.Space.Interpolation.Geometry

namespace GamelibTest.InterpolationGeometry
open Gamelib Gamelib.CameraRig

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

private def tile := Tween.fixed ⟨0,0,1,1⟩
#guard (tile.overlap (.fixed ⟨1,0,1,1⟩)).isNone
#guard (tile.overlap (.fixed ⟨0,0,0,1⟩)).isNone
#guard (tile.overlap tile).map Exposure.witness == some (1/2)

example (a b : Tween) (clear : a.overlap b = none) :
    ¬ (a.sample (1/2)).Overlaps (b.sample (1/2)) :=
  (a.overlap_none_iff b).mp clear _ (by decide +kernel) (by decide +kernel)

end GamelibTest.InterpolationGeometry
