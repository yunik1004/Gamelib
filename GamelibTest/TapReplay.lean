import Gamelib.Interaction.TapPlan.Spaced
import Gamelib.Interaction.TapReplay

namespace GamelibTest.TapReplay

open Gamelib Gamelib.InputCue

private def rows : List (InputCue Nat) :=
  [.press ⟨0,5,⟨6,7,by decide⟩,20,by decide,by decide⟩,
   .rest 0 ⟨3,5,by decide⟩,
   .press ⟨0,0,⟨2,2,by decide⟩,8,by decide,by decide⟩,
   .press ⟨0,6,⟨6,6,by decide⟩,9,by decide,by decide⟩,
   .rest 1 ⟨0,8,by decide⟩]

private def taps : Timeline Nat Nat := [⟨6,0⟩,⟨2,0⟩,⟨6,0⟩]
private def play (now : Nat) := judge rows (tapTrace taps) now

#guard replayEnd ([] : List (InputCue Nat)) == 0
#guard replayEnd rows == 8
#guard replayEnd (rows.take 1) == 7
#guard (plan rows).toOption == some taps
#guard Press.edges (tapTrace taps) == [⟨2,0,2⟩,⟨0,0,6⟩,⟨4,0,6⟩]
#guard (play 8).results ==
  [(.hit,some 0),(.hit,none),(.hit,some 2),(.hit,some 4),(.hit,none)]
#guard (play 8).unused == []
#guard (play 7).results.getLast? == some (.pending,none)
#guard judgeRest 0 ⟨2,5,by decide⟩ (tapTrace taps) 8 == .missed
#guard judgeRest 0 ⟨3,6,by decide⟩ (tapTrace taps) 8 == .missed
#guard (judge rows (tapTrace taps) 8 [0]).results != (play 8).results

example {K : Type} [DecidableEq K] {cs : List (InputCue K)} {xs : Timeline Nat K}
    {gap : K → Nat} (ok : planSpaced gap cs = some xs) :
    (judge cs (tapTrace xs) (replayEnd cs)).unused = [] :=
  ((planSpaced_fits ok).replay (Nat.le_refl _)).2

end GamelibTest.TapReplay
