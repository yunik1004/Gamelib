import Gamelib.Time.VoiceStealing
import Gamelib.Presentation.Captions.Playback

open Gamelib VoicePool
namespace VoiceStealingTest

example (policy : Stealing Nat) (bus : Bool) (xs : List (Booking Bool Nat))
    (enough : required bus xs ≤ policy.limit) :
    policy.durations bus xs = (requests bus xs).map fun v => (v,v.slot.stop - v.slot.start) :=
  @Stealing.durations_full Nat policy Bool _ bus xs enough

def effects : Stealing String where
  limit := 2
  score _ v := match v.task with
    | "wind" => some 0
    | "music" => some 1
    | _ => none

def sounds : List (Booking String String) :=
  [⟨"fx","music",⟨0,10,by decide⟩⟩, ⟨"fx","wind",⟨1,10,by decide⟩⟩,
   ⟨"fx","alert",⟨2,5,by decide⟩⟩, ⟨"fx","dialogue",⟨3,8,by decide⟩⟩,
   ⟨"fx","wind",⟨4,7,by decide⟩⟩, ⟨"fx","music",⟨5,8,by decide⟩⟩]

def trace := effects.frames (prepare "fx" sounds)
#guard trace.map (fun f => f.lost.map Voice.index) == [[],[],[1],[0],[4],[]]
#guard (snapshot trace 4).map Voice.task == ["alert","dialogue"]
#guard (snapshot trace 5).map Voice.task == ["dialogue","music"]
#guard (snapshot trace 8).isEmpty

def policy (n : Nat) : Stealing Nat :=
  ⟨n,fun _ v => if v.task = 2 then none else some v.task⟩

def booking (x : Nat) : Booking Unit Nat := ⟨(),x,⟨1,2,by decide⟩⟩

-- Stable sorting provides a separate reference for victim selection.
def check (xs : List Nat) (limit : Nat) : Bool := Id.run do
  let events := xs.map booking
  let mut playing : List (Voice Nat) := []
  let mut lost := []
  for v in requests () events do
    if playing.length < limit then
      playing := playing ++ [v]
    else
      let choices := (playing.filter (fun x => x.task != 2)).mergeSort
        (fun a b => a.task ≤ b.task)
      match choices.head? with
      | none => lost := lost ++ [v.index]
      | some old =>
        playing := (playing.filter (fun x => x.index != old.index)) ++ [v]
        lost := lost ++ [old.index]
  let frames := (policy limit).frames (prepare () events)
  return frames.map (fun f => (f.playing.map Voice.index,f.lost.map Voice.index)) ==
    [(playing.map Voice.index,lost)]

def checkAll (xs : List Nat) : Nat → Bool
  | 0 => (List.range 6).all (check xs)
  | n+1 => (List.range 3).all fun x => checkAll (x :: xs) n

#guard checkAll [] 5
#guard (effects.frames (prepare "other" sounds)).isEmpty

def lengths := effects.durations "fx" sounds
#guard lengths.map Prod.snd == [3,1,3,5,0,3]
def rows : List (Caption String) :=
  [⟨0,"Music",⟨0,4,by decide⟩⟩,⟨2,"Alert",⟨2,4,by decide⟩⟩,
   ⟨4,"Wind",⟨4,5,by decide⟩⟩]
def report := Caption.auditDurations rows lengths (·.slot.start) (·.task == "alert") 0 0
#guard report.gaps == [(2,4)]
#guard report.outside.map Caption.booking == [0,4]

def simultaneous := [booking 0,booking 1,booking 2]
def short := (policy 1).durations () simultaneous
#guard short.map Prod.snd == [0,0,1]
#guard (Caption.auditDurations [⟨0,"Wind",⟨1,2,by decide⟩⟩] short
  (·.slot.start) (fun _ => false) 10 10).outside.map Caption.booking == [0]

def choices : List (Booking Unit Nat) := (List.range 3).flatMap fun x =>
  [⟨(),x,⟨0,4,by decide⟩⟩,⟨(),x,⟨1,2,by decide⟩⟩,⟨(),x,⟨2,5,by decide⟩⟩]

def durationsMatch (xs : List (Booking Unit Nat)) (limit : Nat) : Bool :=
  let frames := (policy limit).frames (prepare () xs)
  let ds := (policy limit).durations () xs
  ds.all fun (v,n) =>
    (List.range 6).all fun t =>
      (snapshot frames t).any (·.index == v.index) ==
        (decide (v.slot.start ≤ t) && decide (t < v.slot.start+n))

def checkIntervals (xs : List (Booking Unit Nat)) : Nat → Bool
  | 0 => (List.range 4).all (durationsMatch xs)
  | n+1 => choices.all fun b => checkIntervals (b :: xs) n

#guard checkIntervals [] 3

private def speech (v : Voice String) :=
  if v.task == "dialogue" || v.task == "alert" then v.slot.stop - v.slot.start else 0

#guard (Stealing.minimumFor "fx" sounds speech effects.score).toOption == some 2
#guard (Stealing.minimumFor "fx" sounds (fun _ => 0) effects.score).toOption == some 0
#guard (Stealing.minimumFor "other" sounds (fun _ => 10) effects.score).toOption == some 0
#guard match Stealing.minimumFor "fx" sounds (fun _ => 6) effects.score with
  | .error v => v.index == 2
  | .ok _ => false
#guard ({effects with limit := 1}.shortfalls "fx" sounds speech).map
  (fun row : Voice String × Nat => (Voice.index row.1,row.2)) == [(3,0)]
#guard Stealing.leastForDurations () simultaneous (policy 0).score
  (fun ds => ds.map Prod.snd == [0,0,1]) == some 1
#guard Stealing.leastForDurations () simultaneous (policy 0).score
  (fun ds => ds.map Prod.snd == [1,0,0]) == none

-- Count protected ticks directly from snapshots, without using duration reports.
private def checkMinimum (xs : List (Booking Unit Nat)) (mask : Nat) :=
  let need := fun (v : Voice Nat) =>
    if mask.testBit v.index then v.slot.stop - v.slot.start else 0
  let passes := fun limit =>
    let frames := (policy limit).frames (prepare () xs)
    (requests () xs).all fun v =>
      (List.range (need v)).all fun t =>
        (snapshot frames (v.slot.start + t)).any (·.index == v.index)
  (Stealing.minimumFor () xs need (policy 0).score).toOption ==
    (List.range (xs.length+1)).find? passes

#guard choices.all fun x => choices.all fun y => choices.all fun z =>
  (List.range 8).all (checkMinimum [x,y,z])

def traced := Caption.auditTrace rows "fx" sounds (·.task == "alert") 0 0 trace
#guard traced.gaps == [(2,4)]
#guard traced.outside.map Caption.booking == [0,4]

example : ∃ v ∈ requests "fx" sounds, v.index = 2 ∧ v.task == "alert" ∧
    v ∈ snapshot trace 4 ∧
    (∀ c ∈ rows, c.booking = 2 → ¬c.slot.active 4) ∧
    ∀ u, u < 4 → v ∈ snapshot trace u → ∃ c ∈ rows, c.booking = 2 ∧ c.slot.active u :=
  Caption.gapTrace_spec rows "fx" sounds (·.task == "alert") 0 0 trace
    (effects.follows_frames "fx" sounds) (by native_decide)

def fixed : List (Caption String) := [⟨2,"Alert",⟨2,5,by decide⟩⟩]
#guard (Caption.auditTrace fixed "fx" sounds (·.task == "alert") 0 0 trace).ok

example : ∀ v ∈ requests "fx" sounds, v.task == "alert" → ∀ t, v ∈ snapshot trace t →
    ∃ c ∈ fixed, c.booking = v.index ∧ c.slot.active t :=
  ((Caption.auditTrace_iff fixed "fx" sounds (·.task == "alert") 0 0 trace
    (effects.follows_frames "fx" sounds)).mp (by native_decide)).1

end VoiceStealingTest
