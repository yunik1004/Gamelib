import Gamelib.Interaction.TapPlan.Spaced.Diagnosis

namespace GamelibTest.SpacedChecked
open Gamelib Gamelib.InputCue

private def early : InputCue Nat :=
  .press { key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
private def late : InputCue Nat :=
  .press { key := 0, start := 2, target := ⟨2,4,by decide⟩, stop := 4 }
private def other : InputCue Nat :=
  .press { key := 1, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
private def pause : InputCue Nat := .rest 0 ⟨3,4,by decide⟩

private def gap (k : Nat) := if k == 0 then 2 else 0

#guard (planSpacedChecked gap []).toOption == some []
#guard (planSpacedChecked gap [late,early]).toOption == some [⟨3,0⟩,⟨1,0⟩]
#guard match planSpacedChecked gap [late,early,other,pause,early] with
  | .error i => i == 3
  | .ok _ => false
#guard match planSpacedChecked gap [early,early] with
  | .error i => i == 1
  | .ok _ => false
#guard (planSpacedChecked (fun _ => 0) [early,early]).toOption == some [⟨1,0⟩,⟨1,0⟩]

#guard spacedConflict? gap [late,early,other,pause] == some [0,1,3]
#guard spacedRepairs? gap [late,early,other,pause] == some [0,1,3]
#guard spacedRepairs? gap [late,early,other,pause,.rest 0 ⟨1,1,by decide⟩] == some [1]
#guard spacedRepairs? gap [early,early,early] == some []
#guard spacedRepairs? gap [late,early] == none

private def agrees (g : Nat → Nat) (rows : List (InputCue Nat)) :=
  let indices := List.range rows.length
  let conflict := spacedConflict? g rows
  let repairs := spacedRepairs? g rows
  match planSpacedChecked g rows with
  | .ok taps => planSpaced g rows == some taps && conflict.isNone && repairs.isNone
  | .error i =>
    let first := indices.find? fun j => (planSpaced g (rows.take (j+1))).isNone
    let fixes := indices.filter fun j => (planSpaced g (rows.eraseIdx j)).isSome
    first == some i && repairs == some fixes && conflict.any fun (ids : List Nat) =>
      let part := ids.filterMap fun j => rows[j]?
      ids.getLast? == some i && indices.filter (ids.contains ·) == ids &&
        (planSpaced g part).isNone &&
        (List.range part.length).all fun j => (planSpaced g (part.eraseIdx j)).isSome

-- Include a rest that can invalidate an earlier tap and a rest on the other key.
#guard Id.run do
  let choices := [early,late,other,pause,.rest 1 ⟨1,1,by decide⟩]
  for a in choices do
    for b in choices do
      for c in choices do
        for d in choices do
          for g in [gap,fun _ => 0,fun _ => 3] do
            unless agrees g [a,b,c,d] do return false
  return true

end GamelibTest.SpacedChecked
