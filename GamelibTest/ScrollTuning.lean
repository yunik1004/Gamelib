import Gamelib.Interaction.ScrollTuning

open Gamelib
namespace GamelibTest.ScrollTuning

private def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,120⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨0,i*100,80,20⟩,handle := fun _ _ => none}

private def layout : FocusScroll Unit Nat where
  screen := fun _ => ⟨0,0,80,60⟩

private def ui : Gamelib.System (Unit × Nat) Nat Nat where
  initial := ((),0)
  step _ k := if k ≤ 1 then some ⟨((),k),[k]⟩ else none

private def down : ScrollInput Nat := ⟨1,2,false⟩
private def back : ScrollInput Nat := ⟨0,1,true⟩
private def trip := [down,back]
private def slow := [ScrollInput.mk 1 6 true]
private def tune := layout.fitSpeed menu ui (0,0)

-- Pausing at the top passes the optional round trip. Speeds 1 through 59 fail.
#guard (List.range 62).all fun s =>
  (layout.firstFault menu s ui (0,0) trip).isNone == (s == 0 || 60 ≤ s)
#guard tune [trip] == some 0
#guard tune [slow] == some 10
#guard tune [trip,slow] == some 60
#guard tune [slow,trip,slow] == some 60
#guard tune [] == some 0
#guard tune [[]] == some 0
#guard tune [[⟨2,0,false⟩]] == none
#guard tune [[⟨1,0,true⟩]] == none
#guard tune [[down,{back with ticks := 0}],slow] == none
#guard tune [[{down with ticks := 0},back],slow] == some 10

private def blocked := {layout with overlays := fun _ _ => [Rect.mk 0 0 80 60]}
#guard blocked.fitSpeed menu ui (0,0) [[down]] == some 0
#guard blocked.fitSpeed menu ui (0,0) [trip] == none

-- A required deadline can skip the entire range of slower speeds.
private def huge : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,10^15+60⟩
  widgets := [{id := 1,frame := ⟨0,10^15,80,60⟩,handle := fun _ _ => none}]
#guard layout.fitSpeed huge ui (0,0) [[⟨1,1,true⟩]] == some (10^15)

private def small : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,10,66⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨0,i*60,10,6⟩,handle := fun _ _ => none}

-- At six pixels per tick all positive time allowances reach their destination.
private def check (n : Nat) :=
  let inputs := [down,back,ScrollInput.mk 1 1 true,⟨0,0,true⟩,⟨0,2,false⟩,⟨1,0,false⟩]
  let code := fun i => inputs[n / 6^i % 6]?.getD back
  let paths := [[code 0,code 1],[code 2,code 3]]
  let initial := (0,n/1296*3)
  let expected := (List.range 7).find? fun s =>
    paths.all fun path => (layout.firstFault small s ui initial path).isNone
  layout.fitSpeed small ui initial paths == expected

#guard (List.range 3888).all check

-- A return deadline and a forward deadline both require skipping large gaps.
private def tall : Panel Nat Unit Unit Unit where
  viewport := huge.viewport
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨0,i*10^15,80,60⟩,handle := fun _ _ => none}

private def startMoving := [ScrollInput.mk 1 (10^15) true]
#guard layout.fitSpeed tall ui (0,0) [trip,startMoving] == some (10^15)
#guard layout.fitSpeed tall ui (0,0) [[down,⟨1,2,true⟩]] == some (10^15/4)
#guard layout.fitSpeed tall ui (0,0) [[down,⟨0,0,true⟩],startMoving] == none

private def board : Panel Nat Bool Unit Unit where
  viewport := ⟨3,4,7,7⟩
  widgets := [0,1,2].map fun i =>
    {id := i,frame := ⟨3+i%2*6,4+i/2*6,1,1⟩,handle := fun _ _ => none}

private def controls : Gamelib.System (Bool × Nat) Nat Nat where
  initial := (false,0)
  step s k := if k > 2 then none else some ⟨(!s.1,k),[]⟩

private def resized : FocusScroll Bool Nat where
  screen := fun wide => if wide then ⟨5,6,4,2⟩ else ⟨5,6,2,4⟩
  overlays := fun wide _ => if wide then [⟨5,6,1,1⟩] else []

-- Both axes, a changing scroll limit and a screen-space blocker.
private def compare (n : Nat) :=
  let first := ScrollInput.mk (n%3) (n/3%3+1) false
  let last := ScrollInput.mk (n/9%4) (n/36%4) true
  let paths := [[first,last]]
  let initial := (n/144%5,n/720%5)
  let expected := (List.range 9).find? fun s =>
    (resized.firstFault board s controls initial [first,last]).isNone
  resized.fitSpeed board controls initial paths == expected

#guard (List.range 3600).all compare

-- Look past the second optional input before choosing the next candidate.
private def chain : List (ScrollInput Nat) := [⟨1,3,false⟩,⟨1,1,false⟩,back]
#guard layout.fitSpeed tall ui (0,0) [chain,startMoving] == some (10^15)
#guard layout.fitSpeed tall ui (0,0) [[down,⟨1,1,false⟩,⟨1,1,true⟩]] == some (10^15/4)
#guard layout.fitSpeed tall ui (0,0) [[down,down,⟨2,1,true⟩]] == none

-- Cross two screen changes before the last deadline. A required middle item
-- can be followed by another constraint even when it gives no useful bound.
private def chainCheck (n : Nat) :=
  let a := ScrollInput.mk (n%3) (1+n/3%3) false
  let b := ScrollInput.mk (n/9%3) (n/27%3) (n/81%2 == 1)
  let c := ScrollInput.mk (n/162%3) (n/486%3) true
  let initial := (n/1458%2*3,n/2916%2*5)
  let paths := [[a,b,c]]
  let expected := (List.range 9).find? fun s =>
    (resized.firstFault board s controls initial [a,b,c]).isNone
  resized.fitSpeed board controls initial paths == expected

#guard (List.range 5832).all chainCheck

end GamelibTest.ScrollTuning
