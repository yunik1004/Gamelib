import Gamelib.Time.VoiceStealing.GroupedLimits

namespace GamelibTest.GroupedLimits
open Gamelib Gamelib.VoicePool

private def policy (total even odd : Nat) : Grouped Nat Bool where
  pool := ⟨total,fun incoming old =>
    if incoming.task == 2 && old.task == 0 then none else some old.task⟩
  group task := task % 2 == 0
  limit isEven := if isEven then even else odd

private def clip (task : Nat) : Booking Unit Nat := ⟨(),task,⟨0,3,by decide⟩⟩
private def pool := policy 7 1 1
private def sounds := [clip 0,clip 1,clip 2]
private def last (v : Voice Nat) := if v.index == 2 then 3 else 0
private def enough (need : Voice Nat → Nat) (rows : List (Voice Nat × Nat)) :=
  rows.all fun (v,n) => n ≥ need v

-- With one slot, task 1 displaces task 0 before task 2 arrives. A larger
-- pool keeps task 0, which task 2 cannot replace in their shared group.
private def table := pool.limits () sounds (enough last)
#guard table == ⟨#[false,true,false],false⟩
#guard table.minimum == some 1
#guard table.safeFrom == none
#guard !(table.passes (10^30))
#guard pool.leastForDurations () sounds (enough last) == some 1
#guard pool.minimumFor () sounds last == some 1
#guard ((pool.withCapacity 1).durations () sounds).map Prod.snd == [0,0,3]
#guard ((pool.withCapacity 2).durations () sounds).map Prod.snd == [3,3,0]

-- No shared capacity can make both even tasks play in full.
#guard pool.minimumFor () [clip 0,clip 2] (fun _ => 3) == none
#guard pool.minimumFor () [clip 1] (fun _ => 4) == none
#guard pool.minimumFor () sounds (fun _ => 0) == some 0
#guard pool.minimumFor () [] (fun _ => 4) == some 0
#guard pool.limits () [] List.isEmpty == ⟨#[],true⟩
#guard pool.leastForDurations () [] (fun _ => false) == none
#guard (policy 7 0 1).minimumFor () sounds last == none

-- Both policies keep the last two voices. Only the order of losses changes.
private def batch := [clip 0,clip 1,clip 2,clip 3]
private def ranked (swap : Bool) : Grouped Nat Bool :=
  { policy 2 2 2 with pool := ⟨2,fun _ v =>
      some (if swap && v.index == 1 then 0 else v.index + 1)⟩ }

private def order (lost : List Nat) (frames : List (Frame Nat)) :=
  frames.map (fun f => (f.tick,f.playing.map Voice.index,f.lost.map Voice.index)) ==
    [(0,[2,3],lost)]

#guard (ranked false).durations () batch == (ranked true).durations () batch
private def exactTwo := (ranked false).frameLimits () batch (order [0,1])
#guard exactTwo == ⟨#[false,false,true,false],false⟩
#guard ((ranked true).frameLimits () batch (order [0,1])).minimum == none
#guard ((ranked true).frameLimits () batch (order [1,0])) == exactTwo
#guard ((ranked false).frameLimits () batch (order [1,0])).minimum == none
#guard ((ranked false).frameLimits () [] List.isEmpty).safeFrom == some 0

private def scene : List (Booking Unit Nat) := [clip 0,⟨(),1,⟨2,4,by decide⟩⟩]
private def both := (ranked false).frameLimits () scene fun frames =>
  frames.map (fun f => (f.tick,f.playing.map Voice.index)) == [(0,[0]),(2,[0,1])]
private def onlyNew := (ranked false).frameLimits () scene fun frames =>
  frames.any fun f => f.tick == 2 && f.lost.map Voice.index == [0]

#guard both.safeFrom == some 2
#guard onlyNew.minimum == some 1
#guard exactTwo.intersect both == exactTwo
#guard (Limits.shared [both,exactTwo]).minimum == some 2
#guard (Limits.shared [exactTwo,onlyNew]).minimum == none

-- At each capacity, match the complete trace and compare every table entry
-- with a direct replay, including two sizes above peak demand.
#guard [false,true].all fun swap =>
  let p := ranked swap
  let runs := (List.range 7).map fun k => (p.withCapacity k).frames (prepare () batch)
  runs.all fun expected =>
    let limits := p.frameLimits () batch (· == expected)
    (List.range 7).map limits.passes == runs.map (· == expected)

-- Rebuild each pool from scratch, then count audible ticks from snapshots.
-- The schedules have three requests and end no later than tick four.
private def check (xs : List (Booking Unit Nat)) (even odd mask : Nat) :=
  let p := policy 7 even odd
  let need := fun (v : Voice Nat) => if mask.testBit v.index then v.slot.stop - v.slot.start else 0
  let test := enough need
  let sizes := List.range 6
  let verdicts := sizes.map fun k =>
    let frames := (policy k even odd).frames (prepare () xs)
    xs.zipIdx.all fun (x,i) =>
      !mask.testBit i || (List.range (x.slot.stop-x.slot.start)).all fun dt =>
        (snapshot frames (x.slot.start+dt)).any (·.index == i)
  let first := sizes.find? fun k => verdicts[k]?.getD false
  let safe := sizes.find? fun k => (verdicts.drop k).all id
  let limits := p.limits () xs test
  sizes.map limits.passes == verdicts && limits.minimum == first && limits.safeFrom == safe &&
    p.leastForDurations () xs test == first && p.minimumFor () xs need == first

private def schedules (a b c : Nat) : List (List (Booking Unit Nat)) :=
  [[clip a,clip b,clip c],
   [⟨(),a,⟨1,2,by decide⟩⟩,clip b,⟨(),c,⟨2,4,by decide⟩⟩],
   [⟨(),a,⟨2,4,by decide⟩⟩,⟨(),b,⟨1,4,by decide⟩⟩,clip c]]

#guard (List.range 3).all fun a => (List.range 3).all fun b => (List.range 3).all fun c =>
  (schedules a b c).all fun xs => (List.range 3).all fun even =>
    (List.range 3).all fun odd => (List.range 8).all (check xs even odd)

end GamelibTest.GroupedLimits
