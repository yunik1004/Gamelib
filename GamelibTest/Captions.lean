import Gamelib.Presentation.Captions

namespace GamelibTest.Captions
open Gamelib

private def pool : VoicePool Nat := ⟨1,id⟩
private def clips : List (Booking Bool Nat) := [
  ⟨false,5,⟨0,20,by decide⟩⟩, ⟨true,1,⟨2,10,by decide⟩⟩, ⟨true,2,⟨6,8,by decide⟩⟩,
  ⟨true,1,⟨6,8,by decide⟩⟩, ⟨true,1,⟨8,12,by decide⟩⟩]

private def rows : List (Caption String) := [
  ⟨1,"second",⟨4,6,by decide⟩⟩, ⟨1,"first",⟨2,4,by decide⟩⟩, ⟨2,"bell",⟨6,8,by decide⟩⟩, ⟨4,"repeat",⟨8,12,by decide⟩⟩]

private def check (xs : List (Caption String)) (lead linger : Nat := 0) :=
  Caption.audit xs pool true clips (fun _ => true) lead linger

#guard (check rows).ok
#guard (check []).gaps == [(1,2),(2,6),(4,8)]
#guard (check (rows.drop 1)).gaps == [(1,4)]
#guard (Caption.audit (C := String) [] pool true clips (fun v => v.task == 2) 0 0).gaps == [(2,6)]
#guard (Caption.audit rows pool true clips (fun _ => false) 0 0).ok
#guard (Caption.audit rows {pool with limit := 0} true clips (fun _ => true) 10 10).outside.length == 4

private def extra : List (Caption String) := [
  ⟨0,"other bus",⟨1,4,by decide⟩⟩, ⟨1,"interrupted",⟨2,10,by decide⟩⟩, ⟨3,"rejected",⟨6,8,by decide⟩⟩,
  ⟨4,"early",⟨7,10,by decide⟩⟩, ⟨5,"unknown",⟨1,3,by decide⟩⟩]
#guard (check (rows ++ extra)).outside.map (·.booking) == [0,1,3,4,5]
#guard (check (rows ++ extra) 1 4).outside.map (·.booking) == [0,3,5]
#guard (check (rows ++ extra) 0 3).outside.length == 5

#guard Window.coveredUntil [⟨8,12,by decide⟩,⟨1,5,by decide⟩,⟨4,8,by decide⟩,⟨2,3,by decide⟩,⟨1,5,by decide⟩] 2 == 12
#guard Window.coveredUntil [⟨1,3,by decide⟩,⟨4,7,by decide⟩] 3 == 3
#guard Window.coveredUntil [⟨0,1000000000000,by decide⟩] 0 == 1000000000000

-- Compare with a direct scan over every triple of windows on endpoints 0 through 5.
private def windows : List Window := (List.range 5).flatMap fun a =>
  ((List.range 6).filterMap fun b => if h : a < b then some ⟨a,b,h⟩ else none)

private def compareCoverage := windows.all fun x => windows.all fun y => windows.all fun z =>
  (List.range 6).all fun start =>
    let ws := [x,y,z]
    let expected := (List.range 6).find? fun t => start ≤ t && !(ws.any fun w => w.active t)
    some (Window.coveredUntil ws start) == expected

#guard windows.length == 15
#guard compareCoverage

-- Missing rows follow booking order. Extra rows follow reverse caption order.
private def longScene :=
  let ws := (List.range 4096).map fun i => (⟨i,i+1,by omega⟩ : Window)
  let bs : List (Booking Unit Nat) := ws.map fun w => ⟨(),0,w⟩
  let cs : List (Caption Unit) := ws.reverse.map fun w =>
    ⟨if w.start % 1024 == 0 then w.start + 4096 else w.start,(),w⟩
  Caption.audit cs pool () bs (fun _ => true) 0 0

#guard longScene.gaps == [(0,0),(1024,1024),(2048,2048),(3072,3072)]
#guard longScene.outside.map (·.booking) == [7168,6144,5120,4096]

end GamelibTest.Captions
