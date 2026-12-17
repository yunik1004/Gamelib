import Gamelib.Time.Segments
import Gamelib.Time.VoicePlan

namespace GamelibTest.Segments
open Gamelib Gamelib.Booking

private def introScene (carry : Bool) : Segment Bool Nat where
  duration := 3
  bookings := [⟨false,0,⟨0,1,by decide⟩⟩,⟨true,1,⟨1,9,by decide⟩⟩]
  carry := fun b => carry && b.owner

private def next : Segment Bool Nat := ⟨2,[⟨true,2,⟨0,2,by decide⟩⟩],fun _ => false⟩
private def silent : Segment Bool Nat := {duration := 0, bookings := []}

private def play (carry : Bool) (priority : Nat → Nat) : List (Nat × Nat) :=
  match Segment.compile [introScene carry,silent,next] with
  | .error _ => []
  | .ok bs => ((VoicePool.mk 1 priority).durations true bs).map fun (v,n) => (v.index,n)

#guard play true (fun _ => 0) == [(1,8),(2,0)]
#guard play true id == [(1,2),(2,2)]
#guard play false (fun _ => 0) == [(1,2),(2,2)]

#guard match Segment.compile [introScene true,next] 10 with
  | .ok bs => bs.map (fun b => (b.owner,b.task,b.slot.start,b.slot.stop)) ==
      [(false,0,10,11),(true,1,11,19),(true,2,13,15)]
  | _ => false

#guard match Segment.compile ([] : List (Segment Bool Nat)) with
  | .ok [] => true
  | _ => false

private def bad : Segment Bool Nat := { introScene true with duration := 1 }
#guard match Segment.compile [silent,next,bad,bad] with
  | .error e => e == ⟨2,1,1,1⟩
  | _ => false
#guard match Segment.compile [{ next with duration := 0 }] 10 4 with
  | .error e => e == ⟨4,0,0,0⟩
  | _ => false

-- A pause shifts later bookings and counts toward the next error index.
private def pause : Segment Bool Nat := {duration := 5, bookings := []}
#guard match Segment.compile [pause,next,silent,pause,next,pause] 17 42 with
  | .ok bs => bs.map (fun b => (b.slot.start,b.slot.stop)) == [(22,24),(29,31)]
  | .error _ => false
#guard match Segment.compile [pause,next,silent,pause,bad] 17 42 with
  | .error e => e == ⟨46,1,1,1⟩
  | .ok _ => false

-- Compare absolute activity to local playback for every tick through the tail.
private def check (offset len start extra : Nat) (carry : Bool) :=
  let b : Booking Unit Unit := ⟨(),(),⟨start,start+extra+1,by omega⟩⟩
  let s : Segment Unit Unit := ⟨len,[b],fun _ => carry⟩
  let lead : Segment Unit Unit := {duration := offset, bookings := []}
  match Segment.compile [lead,s] with
  | .error e => start ≥ len && e == (⟨1,0,start,len⟩ : StartError)
  | .ok [out] => start < len && (List.range (offset+start+extra+3)).all fun t =>
    out.slot.active t == (offset+start ≤ t && t ≤ offset+start+extra && (carry || t < offset+len))
  | _ => false

#guard (List.range 4).all fun offset => (List.range 5).all fun len =>
  (List.range 5).all fun start => (List.range 4).all fun extra =>
    [false,true].all (check offset len start extra)

-- Large sequences preserve absolute offsets and report the first late
-- start even when the supplied segment index does not begin at zero.
#guard match Segment.compile (List.replicate 100000 next) 17 42 with
  | .ok bs => bs.length == 100000 && bs.zipIdx.all fun (b,i) =>
      b.slot.start == 17 + 2*i && b.slot.stop == 19 + 2*i
  | .error _ => false

#guard match Segment.compile (List.replicate 100000 silent ++ [bad,bad]) 17 42 with
  | .error e => e == ⟨100042,1,1,1⟩
  | .ok _ => false

end GamelibTest.Segments
