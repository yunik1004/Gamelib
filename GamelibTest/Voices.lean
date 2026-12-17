import Gamelib.Time.Voices
import Gamelib.Time.Capacity

namespace GamelibTest.Voices
open Gamelib

section
open scoped Classical
attribute [local instance] VoicePool.instDecidableEqVoice

private def sameVoice (a b : VoicePool.Voice Nat) : Bool := decide (a = b)
private def first : VoicePool.Voice Nat := ⟨0,1,⟨0,1,by decide⟩⟩
#guard sameVoice first first
#guard !sameVoice first {first with index := 1}
#guard !sameVoice first {first with task := 2}
#guard !sameVoice first {first with slot := ⟨0,2,by decide⟩}
end

private def pool : VoicePool Nat := ⟨2,id⟩
private def clips : List (Booking Bool Nat) := [
  ⟨true,2,⟨4,9,by decide⟩⟩,⟨false,99,⟨0,20,by decide⟩⟩,⟨true,1,⟨1,10,by decide⟩⟩,⟨true,2,⟨1,10,by decide⟩⟩,
  ⟨true,8,⟨4,5,by decide⟩⟩,⟨true,3,⟨7,11,by decide⟩⟩,⟨true,3,⟨7,11,by decide⟩⟩]

private def trace := pool.frames true clips
example : (VoicePool.prepareRequests (VoicePool.requests true clips)).frames pool = trace := rfl
#guard ((VoicePool.prepareRequests []).frames pool).isEmpty
#guard trace.map (·.tick) == [1,4,7]
#guard trace.map (fun f => f.started.map (·.index)) == [[3,2],[4],[5,6]]
#guard trace.map (fun f => f.interrupted.map (·.index)) == [[],[2],[3]]
#guard trace.map (fun f => f.rejected.map (·.index)) == [[],[0],[]]
#guard (VoicePool.snapshot trace 0).isEmpty
#guard (VoicePool.snapshot trace 4).map (·.index) == [4,3]
#guard (pool.playingAt true clips 5).map (·.index) == [3]
#guard (pool.playingAt true clips 11).isEmpty
#guard (pool.playingAt false clips 7).map (·.index) == [1]
#guard (({pool with limit := 0} : VoicePool Nat).frames true clips).map (fun f => f.rejected.length) == [2,2,2]
#guard (pool.frames true []).isEmpty

-- The engine can store survivors and losses in a different order.
private def recorded := trace.map fun f =>
  { f with playing := f.playing.reverse, lost := f.lost.reverse }
#guard recorded != trace
#guard VoicePool.allocationIssue trace recorded == none
#guard VoicePool.traceIssue true clips recorded == none
#guard VoicePool.allocationIssue trace (({pool with limit := 1} : VoicePool Nat).frames true clips) ==
  some (.playingCount 1 2 1)
#guard VoicePool.allocationIssue trace ((⟨2,fun _ => 0⟩ : VoicePool Nat).frames true clips) ==
  some (.selection 4 [4,3] [2,3])

private theorem same : VoicePool.SameAllocation trace recorded := by
  unfold recorded
  induction trace with
  | nil => trivial
  | cons f fs ih => exact ⟨rfl,List.reverse_perm .. |>.symm,List.reverse_perm .. |>.symm,ih⟩

example : VoicePool.traceDurations true clips recorded = pool.durations true clips :=
  (same.traceDurations_eq true clips).symm

example (tick : Nat) : (pool.playingAt true clips tick).Perm (VoicePool.snapshot recorded tick) :=
  same.snapshot_perm tick

private def playback := pool.playbackIndex true clips
#guard (VoicePool.indexTrace ([] : List (VoicePool.Frame Nat))).frameAt 0 |>.isNone
#guard (playback.frameAt 0).isNone
#guard (playback.snapshot 4).map (·.index) == [4,3]
#guard (playback.snapshot 5).map (·.index) == [3]
#guard (playback.snapshot 11).isEmpty
#guard (playback.snapshot 2).map (·.index) == [3,2]

-- The last eligible entry wins even for unsorted or repeated timestamps.
#guard ((VoicePool.indexTrace trace.reverse).frameAt 7).map (·.tick) == some 1
#guard ((VoicePool.indexTrace (trace ++ [⟨4,[],[]⟩])).snapshot 4).isEmpty

#guard VoicePool.required true clips == 5
#guard pool.capacity.peakTime true clips == 7
#guard VoicePool.required false clips == 1
#guard VoicePool.required true ([] : List (Booking Bool Nat)) == 0
#guard (pool.firstLoss false clips).isNone
#guard match pool.firstLoss true clips with
  | some f => f.tick == 4 && f.rejected.map (·.index) == [0] && f.interrupted.map (·.index) == [2]
  | none => false
#guard (({pool with limit := 4} : VoicePool Nat).firstLoss true clips).map (·.tick) == some 7
#guard (({pool with limit := 5} : VoicePool Nat).firstLoss true clips).isNone

-- The bus stays within capacity after the first cut. The original reservations
-- still overlap at tick 2, but the interrupted clip cannot cause a second loss.
private def cutoff : List (Booking Unit Nat) := [
  ⟨(),1,⟨0,6,by decide⟩⟩,⟨(),9,⟨1,2,by decide⟩⟩,⟨(),2,⟨2,3,by decide⟩⟩]
private def solo : VoicePool Nat := ⟨1,id⟩
#guard (solo.firstLoss () cutoff).map (·.tick) == some 1
#guard (solo.frames () cutoff).map (·.lost.length) == [0,1,0]
#guard solo.capacity.loadAt () cutoff 2 == 2

#guard (pool.durations true clips).map (fun (v,n) => (v.index,n)) ==
  [(0,0),(2,3),(3,6),(4,1),(5,4),(6,4)]
#guard (pool.durations false clips).map Prod.snd == [20]
#guard (({pool with limit := 0} : VoicePool Nat).durations true clips).map Prod.snd ==
  [0,0,0,0,0,0]
#guard (solo.durations () cutoff).map Prod.snd == [1,1,1]
#guard (solo.durations () []).isEmpty

private def prepared := VoicePool.prepare true clips
#guard (prepared.firstLoss pool).map (·.tick) == some 4
#guard (prepared.firstLoss ⟨4,id⟩).map (·.tick) == some 7
#guard (prepared.firstLoss ⟨5,id⟩).isNone
#guard ((prepared.frames ⟨2,fun _ => 1⟩).map fun f => f.playing.map (·.index)) ==
  [[2,3],[2,3],[2,3]]

-- Reverse chronological input, including an equal-priority pair at each start.
private def longSchedule := VoicePool.prepare () ((List.range 4096).reverse.map fun i =>
  Booking.mk () i ⟨i/2,i/2+1,by omega⟩)
#guard (longSchedule.firstLoss ⟨2,id⟩).isNone
#guard ((longSchedule.frames ⟨1,fun _ => 0⟩).map fun f => f.playing.map (·.task)) ==
  (List.range 2048).map (fun i => [2*i+1])

#guard
  let idx := VoicePool.indexTrace (longSchedule.frames pool)
  (List.range 4096).all fun t =>
    let i := (4095 - t) % 2048
    (idx.snapshot i).map (·.task) == [2*i+1,2*i]

private def essential (v : VoicePool.Voice Nat) :=
  if v.task == 8 then v.slot.stop - v.slot.start else 0

#guard match VoicePool.minimumFor true clips essential id with
  | .ok n => n == 1
  | _ => false
#guard match VoicePool.minimumFor true clips (fun _ => 0) id with
  | .ok n => n == 0
  | _ => false
#guard match VoicePool.minimumFor true clips (fun v => v.slot.stop - v.slot.start) id with
  | .ok n => n == 5
  | _ => false
#guard match VoicePool.minimumFor true clips (fun v => if v.index == 4 then 2 else 0) id with
  | .error v => v.index == 4
  | _ => false
#guard (pool.shortfalls true clips essential).isEmpty
#guard (pool.shortfalls true clips (fun v => v.slot.stop - v.slot.start)).map
  (fun (v,n) => (v.index,n)) == [(0,0),(2,3),(3,6)]
#guard (solo.shortfalls () cutoff (fun _ => 1)).isEmpty
#guard (solo.shortfalls () cutoff (fun v => if v.index == 0 then 2 else 1)).map
  (fun (v,n) => (v.index,n)) == [(0,1)]

-- Shortening the higher-priority clip's requirement does not stop it playing.
-- The second clip still needs another voice until the first one ends.
private def ongoing : List (Booking Unit Nat) := [
  ⟨(),9,⟨0,6,by decide⟩⟩,⟨(),2,⟨2,4,by decide⟩⟩]
#guard match VoicePool.minimumFor () ongoing (fun _ => 1) id with
  | .ok n => n == 2
  | _ => false

-- Advance one tick at a time. Count higher-ranked live candidates for each
-- occurrence independently, breaking ties by start time and then input index.
private def clip (n : Nat) : Booking Unit Nat :=
  let start := n % 3
  ⟨(),(n / 6) % 2,⟨start,start+1+(n/3)%2,by omega⟩⟩

private def check (code : Nat) : Bool := Id.run do
  let sounds := [clip code,clip (code/12),clip (code/144)]
  let budget := code / 1728
  let prepared := VoicePool.prepare () sounds
  let frames := prepared.frames {pool with limit := budget}
  let mut prior : List Nat := []
  let mut played : List Nat := []
  for t in [:5] do
    let eligible := sounds.zipIdx.filter fun (b,i) =>
      b.slot.active t && (b.slot.start == t || prior.contains i)
    let winners := eligible.filter fun (a,i) =>
      (eligible.filter fun (b,j) => a.task < b.task || (a.task == b.task &&
        (b.slot.start < a.slot.start || (a.slot.start == b.slot.start && j < i)))).length < budget
    prior := winners.map Prod.snd
    played := prior ++ played
    let actual := (VoicePool.snapshot frames t).map (·.index)
    if actual.mergeSort != prior then return false
  let durations := ({pool with limit := budget} : VoicePool Nat).durations () sounds
  if durations.map Prod.snd != (List.range 3).map (fun i => played.count i) then return false
  let limit : Capacity Nat := {limit := budget}
  let first := (List.range 5).find? fun t =>
    budget < (sounds.filter fun b => b.slot.active t).length
  let lost := (({pool with limit := budget} : VoicePool Nat).firstLoss () sounds).map (·.tick)
  return lost == first && (prepared.firstLoss ⟨budget,id⟩).map (·.tick) == first &&
    (frames.all fun f => f.lost.isEmpty) == decide (limit.peak () sounds ≤ budget)

#guard (List.range (1728*4)).all check

-- Compare minimum sizing with replaying all four possible limits. Check every
-- subset of bookings with one required tick on each selected occurrence.
private def compareMinimum (code : Nat) : Bool :=
  let sounds := [clip code,clip (code/12),clip (code/144)]
  let choices := (List.range 4).map fun k =>
    let frames := (VoicePool.mk k id).frames () sounds
    (k,sounds.zipIdx.filterMap fun (b,i) =>
      if (VoicePool.snapshot frames b.slot.start).any (·.index == i) then some i else none)
  (List.range 8).all fun mask =>
    let expected := choices.find? fun (_,heard) =>
      (List.range 3).all fun i => !mask.testBit i || heard.contains i
    match VoicePool.minimumFor () sounds (fun v => if mask.testBit v.index then 1 else 0) id with
    | .ok n => expected.map Prod.fst == some n
    | .error _ => false

#guard (List.range 1728).all compareMinimum

private def rank (preferHigh : Bool) (task : Nat) := if preferHigh then task else 1 - task
private def full (v : VoicePool.Voice Nat) := v.slot.stop - v.slot.start
private def weight (v : VoicePool.Voice Nat) := v.index + 1

-- Count missed ticks directly for both policies, including repeated tasks.
private def comparePolicies (code : Nat) : Bool :=
  let sounds := [clip code,clip (code/12),clip (code/144)]
  let budget := code / 1728
  let score := fun policy =>
    let frames := (VoicePool.mk budget (rank policy)).frames () sounds
    (sounds.zipIdx.map fun (b,i) =>
      (i+1) * ((List.range 4).countP fun t =>
        b.slot.active t && !(VoicePool.snapshot frames t).any (·.index == i))).sum
  let high := score true
  let low := score false
  VoicePool.bestPriority () sounds full weight budget [true,false] rank ==
    some (decide (high ≤ low),min high low)

example : ((List.range (1728*4)).all comparePolicies) = true := by native_decide

#guard VoicePool.bestPriority () cutoff full weight 1 [] rank == none
#guard VoicePool.bestPriority () cutoff full (fun _ => 0) 1 [false,true] rank == some (false,0)
#guard VoicePool.bestPriority () cutoff full weight 0 [true,false] rank == some (true,11)
#guard VoicePool.bestPriority false clips full weight 1 [false,true] rank == some (false,0)
#guard VoicePool.bestPriority () ([] : List (Booking Unit Nat)) full weight 0 [true] rank ==
  some (true,0)
#guard solo.shortfallCost () cutoff full weight == 5
#guard solo.shortfallCost () cutoff (fun v => full v + 1) weight == 11

end GamelibTest.Voices
