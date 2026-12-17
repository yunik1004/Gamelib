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

private def indexCheck (i : Nat) : Bool := Id.run do
  let xs : Timeline Nat (KeyChange Nat) := [press (i%4),up (i/4%4),press (i/16%4),
    ⟨i/64%4,1,true⟩,up (i/256%4)]
  let idx := KeyChange.index 0 xs
  for t in List.range 5 do
    let s : Interval Nat := ⟨t,t+i%3,by omega⟩
    for held in [true,false] do
      if idx.quiet s held != KeyChange.quiet 0 s xs held then return false
  return true

#guard (List.range 1024).all indexCheck
#guard (KeyChange.index 0 [press 3,up 3]).quiet p.target
#guard !(KeyChange.index 0 [up 3,press 3]).quiet p.target
#guard !(KeyChange.index 0 [press 4,up 4]).quiet p.target
#guard (KeyChange.index 0 []).quiet p.target
#guard !(KeyChange.index 0 []).quiet p.target true

private def restBatch (now : Nat) : Bool := Id.run do
  let events := [press 6,up 4,press 4,up 6,⟨3,1,false⟩,⟨2,1,true⟩,press 1]
  let rows := (List.range 25).map fun i =>
    (i%3, (⟨i/3,i/3+1,by omega⟩ : Interval Nat))
  let cues := rows.map fun (k,s) => InputCue.rest k s
  let expected := rows.map fun (k,s) =>
    (InputCue.judgeRest k s events now (k == 1),none)
  return (InputCue.judge cues events now [1]).results == expected

#guard (List.range 12).all restBatch

private def atTick (k t : Nat) : Prompt Nat :=
  ⟨k,t,⟨t+1,t+2,by omega⟩,t+3,by dsimp; omega,by dsimp; omega⟩

private def compareAssignment (n : Nat) : Bool := Id.run do
  let ps := [atTick (n%2) (n/2%4), atTick (n/8%2) (n/16%4), atTick 0 (n/64%4)]
  let events := [press 3,up 2,press 1,⟨n/256%4,1,true⟩,up 3,press 3,up 4,press 5]
  let now := n/1024
  let mut xs := (Press.edges events).filter (·.tick ≤ now)
  let mut expected := []
  for q in ps do
    let found := xs.find? fun e => e.key == q.key && q.start ≤ e.tick && e.tick ≤ q.stop
    match found with
    | none => expected := (if now < q.stop then Judgment.pending else .missed,none) :: expected
    | some e =>
      let score := if e.tick < q.target.first then Judgment.early
        else if e.tick ≤ q.target.last then .hit else .late
      expected := (score,some e.id) :: expected
      xs := xs.filter (·.id != e.id)
  let result := Prompt.judge ps events now
  return result.results == expected.reverse && result.unused == xs

#guard (List.range 7168).all compareAssignment

private def longChart : Bool := Id.run do
  let input := (List.range 4096).flatMap fun i => [press (4*i+1),up (4*i+2)]
  let ps := (List.range 4096).map fun i => atTick (i%2) (4*i)
  let result := Prompt.judge ps input 16384
  return result.results.countP (·.1 == .hit) == 2048 &&
    result.unused.map (·.id) == (List.range 2048).map (fun i => i*4+2)

#guard longChart

-- A long run of equal timestamps still assigns each press in source order.
#guard
  let ids := List.range 100000
  let seen := ids.map fun i => (⟨i,0,4⟩ : Press Nat)
  let result := Prompt.judgePresses (List.replicate 100000 p) seen 8
  result.unused.isEmpty && result.results == ids.map fun i => (.hit,some i)

-- Keep rest judgments in chart order on both sides of a consumed press.
#guard
  let quiet := List.replicate 50000 (InputCue.rest 1 p.target)
  let blocked := List.replicate 49999 (InputCue.rest 0 p.target)
  let result := InputCue.judge (quiet ++ .press p :: blocked) [press 4] 8
  result.unused.isEmpty && result.results ==
    List.replicate 50000 (.hit,none) ++ (.hit,some 0) :: List.replicate 49999 (.missed,none)

end GamelibTest.Consumption
