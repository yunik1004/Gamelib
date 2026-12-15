import Gamelib.Interaction.ScrollReplay

open Gamelib
namespace GamelibTest.ScrollReplay

private def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,120⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨0,i*100,80,20⟩,handle := fun _ _ => none}

private def layout : FocusScroll Unit Nat where
  screen := fun _ => ⟨0,0,80,60⟩

private def ui : Gamelib.System (Unit × Nat) Nat Nat where
  initial := ((),0)
  step _ k := if k ≤ 1 then some ⟨((),k),[k]⟩ else none

private def run := layout.playback menu 10 ui (0,0)
private def down : ScrollInput Nat := ⟨1,2,false⟩
private def back : ScrollInput Nat := ⟨0,1,true⟩
private def bad : ScrollInput Nat := ⟨2,0,false⟩

#guard match run.replay [down,back] with
  | some out => out.state.offset == (0,10) && out.state.fault == some (ScrollFault.late (some 2)) &&
      out.signals == [1,0]
  | none => false
#guard (run.replay [down,back,back]).any fun out => out.state.offset == (0,0) &&
  out.state.fault.isNone && out.signals == [1,0,0]
#guard layout.firstFault menu 10 ui (0,0) [down,back,back,bad] == some (1,ScrollFault.late (some 2))
#guard layout.firstFault menu 10 ui (0,0) [back,bad] == some (1,ScrollFault.rejected)
#guard layout.firstFault menu 10 ui (0,0) [down,{back with ticks := 2}] == none
#guard layout.firstFault menu 0 ui (0,0) [{down with required := true}] == some (0,ScrollFault.late none)
#guard layout.firstFault menu 10 ui (0,0) [{down with ticks := 0},back] == none
#guard layout.findMiss menu 10 ui (0,0) [bad,down,back] 1 == RouteResult.cutoff
#guard layout.findMiss menu 10 ui (0,0) [bad,down,back] 2 == RouteResult.found [down,back]
#guard layout.findMiss menu 10 ui (0,0) [bad,back] 2 == RouteResult.unreachable

private def blocked := {layout with overlays := fun _ _ => [Rect.mk 0 0 80 60]}
#guard blocked.firstFault menu 10 ui (0,0) [down,back] == some (1,ScrollFault.geometry .obscured)
#guard (blocked.playback menu 10 ui (0,999)).replay [down] |>.any fun out =>
  out.state.offset == (0,60) && out.state.fault.isNone

-- Compare the single pass with replaying each prefix up to its last key.
private def check (n : Nat) :=
  let choices := [down,back,bad,{down with required := true},{back with ticks := 6}]
  let path := (List.range 5).map fun i => choices[n / 5^i % 5]?.getD bad
  let expected := (List.range path.length).findSome? fun i =>
    (FocusScroll.endpointFault (run.replay (path.take (i+1)))).map (i,·)
  layout.firstFault menu 10 ui (0,0) path == expected

#guard (List.range 3125).all check

end GamelibTest.ScrollReplay
