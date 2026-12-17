import Gamelib.Presentation.CaptionGain
import Gamelib.Time.VoiceStealing.Playback

namespace GamelibTest.CaptionGain
open Gamelib

private def clips : List (Booking Bool Nat) := [
  ⟨false,0,⟨0,20,by decide⟩⟩,⟨true,1,⟨1,9,by decide⟩⟩,
  ⟨true,2,⟨6,8,by decide⟩⟩,⟨true,1,⟨6,8,by decide⟩⟩]

private def pool : VoicePool Nat := ⟨1,id⟩
private def fade (v : VoicePool.Voice Nat) : Fade := if v.index == 1 then ⟨4,4⟩ else {}
private def review (rows : List (Caption String)) (lead linger : Nat := 0) :=
  Caption.auditGain rows pool true clips fade (fun _ => 1/2) (fun v => v.task == 1) lead linger

#guard (review []).gaps == [(1,3)]
#guard (review [⟨1,"a",⟨3,4,by decide⟩⟩,⟨1,"b",⟨5,6,by decide⟩⟩]).gaps == [(1,4)]
#guard (review [⟨1,"b",⟨4,6,by decide⟩⟩,⟨1,"a",⟨3,4,by decide⟩⟩]).ok
#guard (review [⟨1,"a",⟨2,7,by decide⟩⟩] 1 1).ok
#guard (review [⟨1,"a",⟨2,7,by decide⟩⟩] 1 0).outside.length == 1
#guard (review [⟨3,"rejected",⟨6,8,by decide⟩⟩,⟨0,"other",⟨1,3,by decide⟩⟩]
  100 100).outside.map (·.booking) == [3,0]

-- Scan the actual playing voices at each tick, independently of the interval calculation.
private def check (limit rise fall : Nat) (level : Rat) (lead linger : Nat) : Bool :=
  let p := {pool with limit}
  let trace := p.frames true clips
  let ramp := fun (_ : VoicePool.Voice Nat) => Fade.mk rise fall
  let row : Caption Unit := ⟨1,(),⟨3,7,by decide⟩⟩
  let report := Caption.auditGain [row] p true clips ramp (fun _ => level)
    (fun v => v.index == 1) lead linger
  let ticks := (List.range 10).filter fun t =>
    (VoicePool.gains trace ramp t).any fun (v,g) => v.index == 1 && level ≤ g
  let missing := ticks.find? fun t => !row.slot.active t
  let fits := match ticks.head?,ticks.getLast? with
    | some a,some b => a ≤ row.slot.start + lead && row.slot.stop ≤ b + 1 + linger
    | _,_ => false
  report.gaps == (missing.map (1,·)).toList && report.outside.isEmpty == fits

example : ((List.range 3).all fun limit => [0,2,4,9].all fun rise =>
    [0,2,4,9].all fun fall => ([0,1/3,1/2,1,2] : List Rat).all fun level =>
      [0,1,3].all fun lead => [0,1,3].all (check limit rise fall level lead)) = true := by
  native_decide

private def line (v : VoicePool.Voice Nat) := v.index == 1
private def need (n : Nat) (v : VoicePool.Voice Nat) := if line v then n else 0
private def short : List (Caption Unit) := [⟨1,(),⟨3,6,by decide⟩⟩]
private def complete : List (Caption Unit) := [⟨1,(),⟨3,8,by decide⟩⟩]
private def report (limit n : Nat) (cs : List (Caption Unit)) :=
  Caption.auditPlayback cs {pool with limit} true clips fade (fun _ => 1/2) line 0 0 (need n)
private def size (n : Nat) (cs : List (Caption Unit)) :=
  Caption.minimumVoices cs true clips fade (fun _ => 1/2) line 0 0 (need n) id

-- Measured durations include rejected voices. A missing zero-duration
-- record would hide the unsatisfied playback minimum for booking 1.
private def measured (limit : Nat) :=
  Caption.auditPlaybackDurations short fade (fun _ => 1/2) line 0 0 (need 4)
    (({pool with limit} : VoicePool Nat).durations true clips)

#guard (measured 0).shortfalls == [⟨1,0,0,4,5⟩]
#guard (measured 1).shortfalls == [⟨1,5,3,4,5⟩]
#guard (measured 2).timing.gaps == [(1,6)]

-- Preserve repeated measurements in input order. A voice meeting the minimum
-- exactly produces no shortfall, even between two misses.
private def logged : List (VoicePool.Voice Nat × Nat) :=
  let v := VoicePool.Voice.mk 1 1 ⟨1,9,by decide⟩
  [(v,5),(v,6),(v,0),(v,5)]

#guard (Caption.auditPlaybackDurations ([] : List (Caption Unit)) fade (fun _ => 1/2)
    (fun _ => false) 0 0 (need 4) logged).shortfalls ==
  [⟨1,5,3,4,5⟩,⟨1,0,0,4,5⟩,⟨1,5,3,4,5⟩]

#guard (report 0 1 []).timing.ok
#guard (report 0 1 []).shortfalls == [⟨1,0,0,1,5⟩]
#guard (report 1 4 short).shortfalls == [⟨1,5,3,4,5⟩]
#guard (report 2 6 complete).shortfalls == [⟨1,8,5,6,5⟩]
#guard (report 1 3 short).ok
#guard (report 2 3 short).timing.gaps == [(1,6)]
#guard (report 1 4 []).timing.gaps == [(1,3)]
#guard size 0 [] == some 0
#guard size 1 [] == none
#guard size 3 short == some 1
#guard size 4 short == none
#guard size 4 complete == some 2
#guard size 6 complete == none
#guard (Caption.auditPlayback ([] : List (Caption Unit)) pool true clips fade (fun _ => 0)
  (fun _ => false) 0 0 (fun v => if v.index == 3 then 1 else 0)).shortfalls ==
    [⟨3,0,0,1,2⟩]

-- Compare the combined search with separate checks for every limit up to
-- and beyond peak demand. A larger pool can expose new caption gaps.
private def compare (n start length lead linger : Nat) :=
  let cs : List (Caption Unit) := [⟨1,(),⟨start,start+length+1,by omega⟩⟩]
  let level := fun (_ : VoicePool.Voice Nat) => (1/2 : Rat)
  let expected := (List.range 6).find? fun k =>
    let p := {pool with limit := k}
    (p.shortfalls true clips (VoicePool.gainMinimum fade level (need n))).isEmpty &&
      (Caption.auditGain cs p true clips fade level line lead linger).ok
  Caption.minimumVoices cs true clips fade level line lead linger (need n) id == expected

example : ((List.range 7).all fun n => (List.range 5).all fun start =>
    (List.range 8).all fun length => [0,2].all fun lead =>
      [0,2].all (compare n start length lead)) = true := by native_decide

open VoicePool

private def stealing : Stealing Nat :=
  ⟨1,fun _ old => if old.task == 2 then none else some 0⟩
private def trace := stealing.frames (prepare true clips)
private def volume (v : Voice Nat) : Rat := if v.task == 2 then 0 else 1/2
private def mix (rows : List (Caption String)) :=
  Caption.auditMix rows true clips fade (fun _ => true) 0 0 (fun _ => 4)
    volume (fun _ => 1/4) trace

#guard (mix []).timing.gaps == [(1,3)]
#guard (mix []).shortfalls == [⟨1,5,3,4,5⟩,⟨2,2,0,4,0⟩,⟨3,0,0,4,2⟩]
#guard (mix [⟨1,"a",⟨3,6,by decide⟩⟩]).timing.ok
#guard (mix [⟨2,"muted",⟨6,8,by decide⟩⟩]).timing.outside.map Caption.booking == [2]

private def compareMix (frames : List (Frame Nat)) (rise fall : Nat) (gain cutoff : Rat) :=
  let curve : Fade := ⟨rise,fall⟩
  let ds := traceGainDurations true clips (fun _ => curve) (fun _ => Fade.levelFor gain cutoff) frames
  ds.all fun (v,n) =>
    let firstTick := v.slot.start + curve.riseTicks v.slot (Fade.levelFor gain cutoff)
    (List.range 11).all fun t =>
      let present := (snapshot frames t).any (·.index == v.index)
      let output := curve.gain v.slot t * (if gain ≤ 0 then 0 else gain)
      (present && decide (cutoff ≤ output)) == (decide (firstTick ≤ t) && decide (t < firstTick+n))

#guard [trace,pool.frames true clips].all fun frames =>
  [0,1,4,10].all fun rise => [0,1,4,10].all fun fall =>
    ([-1,0,1/2,1,2] : List Rat).all fun gain =>
      ([-1,0,1/4,1/2,1,2,3] : List Rat).all (compareMix frames rise fall gain)

private def options (cs : List (Caption Unit)) (n : Nat) (rule : Allocation Nat) :=
  Caption.mixLimits cs true clips fade line 0 0 (need n) volume (fun _ => 1/4) rule

-- A third channel extends the spoken line past its subtitle.
#guard options short 3 (.stealing stealing.score) == ⟨#[false,true,true],false⟩
#guard options short 3 (.priority id) == ⟨#[false,true,false],false⟩
#guard (options complete 4 (.stealing stealing.score)).safeFrom == some 3
#guard (options complete 4 (.priority id)).minimum == some 2
#guard (Limits.shared [options short 3 (.stealing stealing.score),
    options complete 4 (.priority id)]).minimum == some 2

-- Scan the actual output at each tick, including muted arrivals and
-- capacities above peak. Only booking 1 needs captions and minimum playback.
private def checkLimits (rule : Allocation Nat) (cap : Rat) (n start length : Nat) :=
  let row : Caption Unit := ⟨1,(),⟨start,start+length+1,by omega⟩⟩
  let profile := Caption.mixLimits [row] true clips fade line 0 0 (need n) volume (fun _ => cap) rule
  (List.range 6).all fun k =>
    let frames := rule.frames (prepare true clips) k
    let ticks := (List.range 10).filter fun t =>
      (snapshot frames t).any fun v =>
        line v && cap ≤ volume v * (fade v).gain v.slot t
    profile.passes k == (n ≤ ticks.length && ticks == List.range' start (length+1))

#guard ([.priority id,.stealing stealing.score] : List (Allocation Nat)).all fun rule =>
  ([0,1/4,1/2,1] : List Rat).all fun cap =>
    [0,3,5].all fun n => [1,3,5].all fun start => [0,2,4,7].all (checkLimits rule cap n start)

end GamelibTest.CaptionGain
