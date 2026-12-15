import Gamelib.Interaction.Consumption

namespace GamelibTest.Consumption
open Gamelib

private def p : Prompt Nat :=
  { key := 0, start := 2, target := ⟨4,6,by decide⟩, stop := 8 }
private def press (t : Nat) : Timed Nat (KeyChange Nat) := ⟨t,0,true⟩
private def up (t : Nat) : Timed Nat (KeyChange Nat) := ⟨t,0,false⟩
private def pair := Prompt.judge [p,p]
#guard (pair [press 4] 8).results == [(.hit,some 0),(.missed,none)]
#guard (pair [press 4,press 5] 7).results == [(.hit,some 0),(.pending,none)]
#guard (pair [press 4,up 4,press 4] 8).results == [(.hit,some 0),(.hit,some 2)]
#guard (pair [press 6,up 5,press 2] 8).results == [(.early,some 2),(.hit,some 0)]
#guard (pair [press 8,up 8,press 9] 8).results == [(.late,some 0),(.missed,none)]
#guard (Prompt.judge [p] [press 4] 8 [0]).results == [(.missed,none)]
#guard (pair [press 4,⟨5,1,true⟩,press 9] 8).unused == [⟨1,1,5⟩]
#guard (pair [press 4] 3).results == [(.pending,none),(.pending,none)]
#guard !KeyChange.quiet 0 p.target [press 1]
#guard KeyChange.quiet 0 p.target [press 1,up 3,press 7]
#guard !KeyChange.quiet 0 p.target [press 6]
#guard !KeyChange.quiet 0 p.target [] true

private def mixed : List (InputCue Nat) := [.press p,.rest 0 p.target,.press p,.rest 1 p.target]
#guard (InputCue.judge mixed [press 4] 8).results ==
  [(.hit,some 0),(.missed,none),(.missed,none),(.hit,none)]
#guard (InputCue.judge mixed [press 6] 5).results == List.replicate 4 (.pending,none)
#guard (InputCue.judge mixed [press 6] 6).results ==
  [(.hit,some 0),(.missed,none),(.pending,none),(.hit,none)]
#guard (InputCue.judge mixed [up 4] 4 [0]).results ==
  [(.pending,none),(.missed,none),(.pending,none),(.pending,none)]
#guard (InputCue.judge mixed [press 6,up 5,press 4] 6).results ==
  [(.hit,some 2),(.missed,none),(.hit,some 0),(.hit,none)]
#guard (InputCue.judge [.rest 0 p.target] [press 4] 4).unused == [⟨0,0,4⟩]
#guard InputCue.judgeRest 0 p.target [up 3,press 7] 6 true == .hit
#guard InputCue.judgeRest 0 p.target [] 3 true == .pending

end GamelibTest.Consumption
