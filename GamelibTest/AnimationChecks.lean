import Gamelib.Presentation.Feedback.Animation

namespace GamelibTest.AnimationChecks
open Gamelib

private def timelines : Nat → List (Timeline Nat Bool)
  | 0 => [[]]
  | n+1 =>
    let tails := timelines n
    (List.range 3).flatMap fun t =>
      [false,true].flatMap fun b => tails.map (⟨t,b⟩ :: ·)

private def check (fs : Timeline Nat Bool) :=
  let clip := Animation.mk fs
  let starts := fs.zipIdx.filter fun (f,i) =>
    f.event && (i == 0 || !(fs[i-1]?.any (·.event)))
  let times := fs.map Timed.atTime
  clip.pulses id == starts.length &&
    (List.range 4).all fun duration =>
      (List.range 6).all fun count =>
        let expected := fs.length == count && times.head? == some 0 &&
          decide (times.Pairwise (· < ·)) && times.all (· < duration)
        clip.fits duration count == expected

#guard ((List.range 5).flatMap timelines).length == 1555
#guard ((List.range 5).flatMap timelines).all check

private def longClip : Animation Nat Bool :=
  ⟨(List.range 100000).map fun i => ⟨i,i % 4 < 2⟩⟩

#guard longClip.pulses id == 25000
#guard longClip.fits 100000 100000
#guard !longClip.fits 99999 100000
#guard !longClip.fits 100000 99999

end GamelibTest.AnimationChecks
