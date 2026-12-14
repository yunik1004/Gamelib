import Gamelib.Time.Channels

open Gamelib
namespace ChannelTest

abbrev Clip := Booking Bool Nat
def cue (id start duration : Nat) : Clip := ⟨true,id,⟨start,start+duration+1,by omega⟩⟩

def queue : List Clip :=
  [cue 3 4 1,cue 2 1 3,cue 1 0 3,⟨false,4,⟨0,20,by decide⟩⟩]
def ids (xs : List Clip) := (Booking.channels true xs).map fun row => row.map Booking.task

#guard ids queue == [[1,3],[2]]
#guard ids [] == []
#guard ids [cue 1 0 2,cue 1 0 2] == [[1],[1]]
#guard ids [cue 1 0 1,cue 2 2 2,cue 3 5 1] == [[1,2,3]]
#guard ids [cue 1 1 1000000000,cue 2 2 1,cue 3 4 1] == [[1],[2,3]]
#guard (Booking.channels false queue).length == 1
#guard (Booking.channels true queue).length == ({limit := 1} : Capacity Nat).peak true queue

-- Independently try every channel assignment up to the proposed minimum.
private def assign : List Clip → List (List Clip) → Bool
  | [], _ => true
  | x :: xs, rows =>
    rows.zipIdx.any fun (row,index) =>
      row.all (fun y => x.slot.stop ≤ y.slot.start || y.slot.stop ≤ x.slot.start) &&
      assign xs (rows.set index (x :: row))

private def check (xs : List Clip) : Bool :=
  let rows := Booking.channels true xs
  let n := rows.length
  (rows.flatten.map Booking.task).mergeSort == (xs.map Booking.task).mergeSort &&
    rows.all (fun row => row.zip row.tail |>.all fun (x,y) => x.slot.stop ≤ y.slot.start) &&
    assign xs (List.replicate n []) && !assign xs (List.replicate (n-1) [])

private def samples : Nat → List (List Clip)
  | 0 => [[]]
  | n+1 =>
    let rest := samples n
    [(0,0),(0,2),(1,0),(1,1),(2,1),(3,0)].flatMap fun (start,duration) =>
      rest.map (cue n start duration :: ·)

#guard (samples 4).all check

private def batch (count width : Nat) :=
  (List.range count).map fun i => cue i i (width-1)

#guard (Booking.channels true (batch 5000 5000)).length == 5000
#guard (Booking.channels true (batch 10000 5)).length == 5
#guard (Booking.channels true (batch 1026 513)).all (·.length == 2)

end ChannelTest
