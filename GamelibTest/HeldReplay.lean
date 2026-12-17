import Gamelib.Interaction.TapPlan.Held
import Gamelib.Interaction.HeldReplay

namespace GamelibTest.HeldReplay
open Gamelib Gamelib.InputCue

private def rule (k : Nat) : Timing := { hold := if k == 0 then 3 else 0 }

private def exactAt (k t : Nat) : InputCue Nat :=
  .press ⟨k,t,⟨t,t,Nat.le_refl _⟩,t,Nat.le_refl _,Nat.le_refl _⟩

private def rows :=
  [exactAt 0 5,exactAt 1 3,exactAt 0 2,exactAt 1 3,rest 1 ⟨4,5,by decide⟩]

private def starts : Timeline Nat Nat := [⟨5,0⟩,⟨3,1⟩,⟨2,0⟩,⟨3,1⟩]
private def trace := heldTrace rule starts

#guard planHeld rule rows == some starts
#guard replayEnd rows == 5
#guard trace == [⟨2,0,true⟩,⟨3,1,true⟩,⟨3,1,false⟩,⟨3,1,true⟩,⟨3,1,false⟩,
  ⟨5,0,false⟩,⟨5,0,true⟩,⟨8,0,false⟩]
#guard (judge rows trace 5).results ==
  [(.hit,some 6),(.hit,some 1),(.hit,some 0),(.hit,some 3),(.hit,none)]
#guard (judge rows trace 5).unused == []
#guard (judge rows trace 4).results.head? == some (.pending,none)
#guard judgeRest 0 ⟨8,9,by decide⟩ trace 9 == .missed
#guard judgeRest 0 ⟨9,9,by decide⟩ trace 9 == .hit
#guard planHeld rule (rows ++ [rest 0 ⟨8,9,by decide⟩]) == none

-- A second down before the release does not create another press.
#guard (Press.edges (heldTrace rule [⟨2,0⟩,⟨4,0⟩])).map Press.toTap == [⟨2,0⟩]

private def check (i : Nat) :=
  let a := i%4
  let b := i/4%4
  let h := i/16%4
  let j := i/64%4
  let rules := fun k : Nat => ({hold := if k == 0 then h else j} : Timing)
  let cs := [exactAt 1 (b+j),exactAt 0 (a+h),exactAt 1 b,exactAt 0 a,
    rest 0 ⟨a+h+h+1,a+h+h+2,by omega⟩,rest 1 ⟨b+j+j+1,b+j+j+1,Nat.le_refl _⟩]
  match planHeld rules cs with
  | none => false
  | some xs =>
    let events := heldTrace rules xs
    let result := judge cs events (replayEnd cs)
    (review rules cs events).passed &&
    (Press.edges events).map Press.toTap == xs.mergeSort Timed.noLater &&
      result.unused.isEmpty && result.results.all (·.1 == Judgment.hit)

#guard (List.range 256).all check

example {K : Type} [DecidableEq K] {cs : List (InputCue K)} {xs : Timeline Nat K}
    {rules : K → Timing} (ok : planHeld rules cs = some xs) :
    (judge cs (heldTrace rules xs) (replayEnd cs)).unused = [] :=
  ((planHeld_fits ok).replay (Nat.le_refl _)).2

#guard (review rule rows trace).passed
#guard reviewEnd rows trace == 8
#guard reviewEnd [InputCue.press (K := Nat) ⟨0,0,⟨0,1,by decide⟩,9,by decide,by decide⟩] [] == 9
#guard (review rule [] []).passed
#guard (review rule [exactAt 0 5] []).judgments.results == [(.missed,none)]
#guard (review rule [exactAt 0 5] [⟨5,0,true⟩,⟨6,0,false⟩]).judgments.results == [(.hit,some 0)]
#guard !(review rule [exactAt 0 5] [⟨5,0,true⟩,⟨6,0,false⟩]).passed
#guard !(review rule [exactAt 0 5] [⟨5,0,true⟩]).passed
#guard !(review rule [rest 0 ⟨2,3,by decide⟩,exactAt 0 2] [⟨2,0,true⟩,⟨5,0,false⟩]).passed

private def extra := review rule rows (trace ++ [⟨100,0,true⟩,⟨103,0,false⟩])
#guard extra.issues == []
#guard extra.judgments.unused == [⟨8,0,100⟩]
#guard !extra.passed

end GamelibTest.HeldReplay
