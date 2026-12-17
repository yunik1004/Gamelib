import Gamelib.Presentation.Captions.Durations

namespace GamelibTest.CaptionDurationIndex
open Gamelib Gamelib.VoicePool

private def allowed := [Window.mk 0 4,Window.mk 4 8,Window.mk 2 8,Window.mk 1 8]
private def index := Window.prepareEnclosures allowed
#guard index.lookup? (Window.mk 0 8) == none
#guard index.lookup? (Window.mk 2 8) == some (Window.mk 2 8)
#guard index.lookup? (Window.mk 4 6) == some (Window.mk 4 8)
#guard index.lookup? (Window.mk 0 4) == some (Window.mk 0 4)
#guard (Window.prepareEnclosures []).lookup? (Window.mk 0 1) == none

private def windows := [Window.mk 2 3,Window.mk 0 2,Window.mk 0 1,
  Window.mk 1 2,Window.mk 1 3,Window.mk 0 3]
#guard (List.range 64).all fun mask =>
  let xs := (windows.zipIdx.filter fun (_,i) => mask.testBit i).map Prod.fst
  let idx := Window.prepareEnclosures xs
  windows.all fun q =>
    let fits := xs.filter fun w => w.start ≤ q.start && q.stop ≤ w.stop
    idx.lookup? q == fits.maxOn? Window.stop

private def row (i text : Nat) (slot : Window) : Caption Nat := ⟨i,text,slot⟩
private def voice (i : Nat) (required : Bool) (slot : Window) (n : Nat) : Voice Bool × Nat :=
  (⟨i,required,slot⟩,n)

private def rows := [row 7 1 (Window.mk 0 8),row 7 2 (Window.mk 1 4),
  row 8 3 (Window.mk 2 4),row 7 4 (Window.mk 10 12),row 7 1 (Window.mk 0 8),
  row 9 5 (Window.mk 0 1)]

-- The long rows cover both adjacent voices but neither voice permits a long row.
private def check (padding lead linger : Nat) :=
  let ds := [voice 7 true (Window.mk 0 4) 4,voice 8 true (Window.mk 1 4) 3,
    voice 7 true (Window.mk 4 8) 4,voice 7 false (Window.mk 10 12) 2,
    voice 7 true (Window.mk 9 10) 1,voice 7 true (Window.mk 9 10) 1] ++
    List.replicate padding (voice 7 true (Window.mk 0 12) 0)
  let r := Caption.auditDurations rows ds (·.slot.start) (·.task) lead linger
  (r.gaps,r.outside.map (·.content))

#guard [0,10,11,12,100].all fun n =>
  check n 0 0 == ([(8,1),(7,9),(7,9)],[1,1,5]) &&
  check n 4 0 == ([(8,1),(7,9),(7,9)],[5]) &&
  check n 0 4 == ([(8,1),(7,9),(7,9)],[5])

private def longBooking (size : Nat) :=
  let ds := (List.range size).map fun i =>
    voice 1 true (Window.mk (2*i) (2*i+1) (by omega)) 1
  let cs := ds.reverse.map fun (v,_) => row 1 0 v.slot
  (Caption.auditDurations cs ds (·.slot.start) (·.task) 0 0).ok

#guard longBooking 10000

end GamelibTest.CaptionDurationIndex
