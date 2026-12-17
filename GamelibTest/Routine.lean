import Gamelib.AI.Routine
import Gamelib.Verification.Reachability.Search

namespace GamelibTest.Routine
open Gamelib

private def ready : Routine Bool Bool Unit := Routine.leaf (Behavior.condition id)
private def work : Routine Bool Bool Nat where
  initial := 0
  tick n _ := if n < 2 then (.running true,n+1) else (.success,99)

private def saved := ready.sequence .resume work
private def guarded := ready.sequence .reactive work
#guard saved.trace saved.initial [true,false,false,false] ==
  ([.running true,.running true,.success,.failure],saved.initial)
#guard guarded.trace guarded.initial [true,false,true] ==
  ([.running true,.failure,.running true],.right 1)
#guard work.step 2 true == (.success,0)
#guard work.trace 1 [] == ([],1)

-- Each third tick resets memory. The last tick starts another run.
#guard
  let expected := (List.range 100000).map fun i =>
    if i % 3 == 2 then Status.success else .running true
  work.trace work.initial (List.replicate 100000 true) == (expected,1)

private def urgent : Routine Bool Bool Unit :=
  Routine.leaf fun s => if s then .running false else .failure

private def interrupt := urgent.selector .reactive work
private def finish := urgent.selector .resume work
#guard interrupt.trace interrupt.initial [false,true,false] ==
  ([.running true,.running false,.running true],.right 1)
#guard finish.trace finish.initial [false,true,true,true] ==
  ([.running true,.running true,.success,.running false],.left ())

-- External closure invalidates work that previously passed its entry test.
private def world : Gamelib.System Bool Bool Bool where
  initial := true
  step openNow act :=
    if act && !openNow then none else some ⟨act,[act]⟩

private def inputs : List (Routine.Input Bool) := [.tick,.external false]
#guard (saved.system world).findRoute inputs 2 (saved.rejected world) == .found inputs
#guard (saved.system world).findRoute inputs 1 (saved.rejected world) == .cutoff
#guard (guarded.system world).findRoute inputs 5 (guarded.rejected world) == .unreachable
#guard ((saved.system world).replay (inputs ++ [.tick])).isNone
#guard match (guarded.system world).replay (inputs ++ [.tick]) with
  | some c => c.signals == [true,false] && c.state == (false,guarded.initial)
  | none => false

-- Each pair of stateless leaves agrees with the original reactive combinators.
private def results : List (Status Bool) := [.success,.failure,.running true,.running false]
#guard results.all fun a => results.all fun b =>
  let x : Behavior Unit Bool := fun _ => a
  let y : Behavior Unit Bool := fun _ => b
  let seq := (Routine.leaf x).sequence .reactive (Routine.leaf y)
  let sel := (Routine.leaf x).selector .reactive (Routine.leaf y)
  [Routine.Cursor.left (),.right ()].all fun c =>
    (seq.step c ()).1 == Behavior.sequence [x,y] () &&
    (sel.step c ()).1 == Behavior.selector [x,y] ()

-- The world stays open, but job progress prevents a false cycle.
#guard work.inspect world 2 == .cutoff (true,2)
#guard work.inspect world 3 == .stopped 2 (true,2) .success
private def closed := {world with initial := false}
#guard work.inspect closed 1 == .stopped 0 (false,0) (.rejected true)
#guard guarded.inspect closed 1 == .stopped 0 (false,guarded.initial) .failure
private def patrol : Routine Bool Bool Nat :=
  ⟨0,fun n _ => (.running true,if n == 3 then 1 else n+1)⟩
#guard patrol.inspect world 4 == .cycle 1 4 (true,1)
#guard patrol.inspect world 3 == .cutoff (true,3)
#guard (Routine.leaf (fun _ => .running true)).inspect world 1 == .cycle 0 1 (true,())

#guard match (patrol.timeline world 4).get? (10^30) with
  | some (.ok (true,1)) => true
  | _ => false
#guard match (work.timeline closed 1).get? 99 with
  | some (.error (.rejected true)) => true
  | _ => false

end GamelibTest.Routine
