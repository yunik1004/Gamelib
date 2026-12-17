import Gamelib.Time.Voices.Planning
import Gamelib.Time.Fade
import Gamelib.Time.Segments

namespace GamelibTest.Fade
open Gamelib Gamelib.Booking

#guard Fade.progress 0 0 == 1 && Ramp.fraction 0 0 == 0
#guard Fade.progress 0 5 == 1 && Ramp.fraction 0 5 == 0
#guard Fade.progress 3 0 == 0 && Fade.progress 3 1 == 1/3
#guard Fade.progress 3 3 == 1 && Fade.progress 3 4 == 1

example (d n : Nat) (h : 0 < d) :
    Fade.progress d n = Ramp.fraction d n := Fade.progress_eq_fraction h n

#guard (List.range 17).all fun d => (List.range 21).all fun n =>
  let p := Fade.progress d n
  let q := Ramp.fraction d n
  (p == 1) == (d ≤ n) && (q == 1) == (0 < d && d ≤ n) &&
    (d == 0 || p == q) && p ≤ Fade.progress d (n+1) &&
    (List.range (n+1)).all fun i =>
      Fade.progress (min d n) i * p == Fade.progress d i

private def a : Window := ⟨1,8,by decide⟩
private def b : Window := ⟨4,10,by decide⟩
#guard Fade.crossfade a b == some (⟨0,4⟩,⟨4,0⟩)
#guard Fade.crossfade b a == none
#guard Fade.crossfade a ⟨3,6,by decide⟩ == none
#guard Fade.crossfade a ⟨9,12,by decide⟩ == none
#guard Fade.crossfade a ⟨8,12,by decide⟩ == some ({},{})
#guard Fade.crossfade a a == some (⟨0,7⟩,⟨7,0⟩)

private def music : Segment Unit Nat where
  duration := 4
  bookings := [⟨(),0,a⟩]
  carry := fun _ => true

private def arrival : Segment Unit Nat where
  duration := 6
  bookings := [⟨(),1,⟨0,6,by decide⟩⟩]

private def mix (limit : Nat) (tick : Nat) : List (Nat × Rat) :=
  match Segment.compile [music,arrival], Fade.crossfade a b with
  | .ok bs, some (outgoing,incoming) =>
    let trace := (VoicePool.mk limit id).frames () bs
    let fade := fun (v : VoicePool.Voice Nat) => if v.index == 0 then outgoing else incoming
    (VoicePool.gains trace fade tick).map fun (v,gain) => (v.task,gain)
  | _,_ => []

#guard mix 2 3 == [(0,1)]
#guard mix 2 4 == [(1,0),(0,1)]
#guard mix 2 5 == [(1,1/4),(0,3/4)]
#guard mix 2 8 == [(1,1)]
#guard mix 2 10 == []
#guard mix 1 4 == [(1,0)]
#guard mix 1 5 == [(1,1/4)]
#guard mix 0 5 == []

-- Check capped ramps from both ends against the fractions of elapsed
-- and remaining ticks, including windows too short to reach full gain.
private def check (n rise fall : Nat) : Bool :=
  let w : Window := ⟨2,n+3,by omega⟩
  let f : Fade := ⟨rise,fall⟩
  let scale := fun (ticks ramp : Nat) =>
    if ramp == 0 then (1 : Rat) else min 1 ((ticks : Rat) / (min ramp (n+1) : Nat))
  (List.range (n+5)).all fun t =>
    let expected := if t < 2 || t ≥ n+3 then 0 else min (scale (t-2) rise) (scale (n+3-t) fall)
    f.gain w t == expected

#guard (List.range 8).all fun n => (List.range 10).all fun rise =>
  (List.range 10).all (check n rise)

private def levelCheck (n rise fall : Nat) (level : Rat) : Bool :=
  let w : Window := ⟨2,n+3,by omega⟩
  let f : Fade := ⟨rise,fall⟩
  let actual := (List.range (n+1)).map fun i => decide (level ≤ f.gain w (2+i))
  let over := f.above w level
  ((List.range (n+5)).all fun t =>
    over.any (·.active t) == (w.active t && decide (level < f.gain w t))) &&
  (List.range (n+2)).all fun played =>
    let count := ((actual.take played).filter id).length
    f.gainTicks w level played == count &&
      (List.range (n+3)).all fun need =>
        decide (f.requiredTicks w level need ≤ played) == decide (need ≤ count)

example : ((List.range 6).all fun n => (List.range 8).all fun rise =>
    (List.range 8).all fun fall =>
      ([-1,0,1/3,1/2,2/3,1,2] : List Rat).all (levelCheck n rise fall)) = true := by
  native_decide

private def tracks : List (Booking Unit Nat) := [⟨(),0,a⟩,⟨(),1,b⟩]
private def ramp (v : VoicePool.Voice Nat) : Fade :=
  if v.index == 0 then ⟨4,2⟩ else {}
private def indexed := (VoicePool.mk 1 id).playbackIndex () tracks
#guard (indexed.gains ramp 1).map Prod.snd == [0]
#guard (indexed.gains ramp 4).map (fun (v,g) => (v.index,g)) == [(1,1)]
#guard (indexed.gains ramp 10).isEmpty
#guard (indexed.gains ramp 3).map Prod.snd == [1/2]

private def minimum (n : Nat) :=
  VoicePool.gainMinimum ramp (fun _ => 1/2) (fun v => if v.index == 0 then n else 0)
#guard ((VoicePool.mk 1 id).gainDurations () tracks ramp (fun _ => 1/2)).map Prod.snd == [1,6]
#guard ((VoicePool.mk 2 id).gainDurations () tracks ramp (fun _ => 1/2)).map Prod.snd == [5,6]
#guard match VoicePool.minimumFor () tracks (minimum 1) id with
  | .ok 1 => true
  | _ => false
#guard match VoicePool.minimumFor () tracks (minimum 2) id with
  | .ok 2 => true
  | _ => false
#guard match VoicePool.minimumFor () tracks (minimum 6) id with
  | .error v => v.index == 0
  | _ => false
#guard (Fade.mk 1000000000 0).gainTicks ⟨0,1000000000,by decide⟩ (1/2) 1000000000 == 500000000

end GamelibTest.Fade
