import Gamelib.Presentation.Feedback.Audio
import Gamelib.Time.Schedule
import Gamelib.Presentation.LoopPlayback
import Gamelib.Presentation.LoopMix
import Gamelib.Interaction.Loop

namespace GamelibTest.LoopScene
open Gamelib

private def menu : LoopScene Nat Nat := ⟨[(1,10),(2,20),(3,30),(1,99)]⟩
private def level : LoopScene Nat Nat := ⟨[(4,40),(3,31),(2,20),(4,99)]⟩
private def silent : LoopScene Nat Nat := {}

#guard menu.handoff level 7 [5,6] ==
  [.inr (1,⟨7,.stop 10⟩),.inr (3,⟨7,.stop 30⟩),.inl 5,.inl 6,
   .inr (4,⟨7,.start 40⟩),.inr (3,⟨7,.start 31⟩)]
#guard menu.handoff menu 7 [5] == [.inl 5]
#guard level.handoff silent 9 ([] : List Nat) ==
  [.inr (4,⟨9,.stop 40⟩),.inr (3,⟨9,.stop 31⟩),.inr (2,⟨9,.stop 20⟩)]

private def game : System (LoopScene Nat Nat) (Timed Nat Nat) Nat where
  initial := silent
  step _ f := match f.event with
    | 0 => some ⟨silent,[]⟩
    | 1 => some ⟨menu,[1]⟩
    | 2 => some ⟨level,[2]⟩
    | _ => none

private def run := (game.withLoopScenes id).replay
#guard (run [⟨0,1⟩,⟨7,2⟩,⟨7,0⟩]).any fun out =>
  out.state == silent && out.signals.filterMap Sum.getLeft? == [1,2] &&
    out.signals.filterMap (LoopCommand.select 2) == [⟨0,.start 20⟩,⟨7,.stop 20⟩] &&
    out.signals.filterMap (LoopCommand.select 3) ==
      [⟨0,.start 30⟩,⟨7,.stop 30⟩,⟨7,.start 31⟩,⟨7,.stop 31⟩]
#guard (run [⟨0,1⟩,⟨1,3⟩]).isNone

-- Each scene has three independently absent or active channels in either order.
private def scene (code : Nat) : LoopScene Nat Nat :=
  let keys := if code < 27 then [0,1,2] else [2,1,0]
  ⟨keys.filterMap fun c =>
    match code / 3^c % 3 with
    | 0 => none
    | k+1 => some (c,k)⟩

#guard (List.range 54).all fun i => (List.range 54).all fun j =>
  let a := scene i
  let b := scene j
  let stops : List (Nat ⊕ (Nat × Timed Nat (LoopCommand Nat))) := a.entries.filterMap fun (c,k) =>
    if b.owner c == some k then none else some (.inr (c,⟨8,.stop k⟩))
  let starts : List (Nat ⊕ (Nat × Timed Nat (LoopCommand Nat))) := b.entries.filterMap fun (c,k) =>
    if a.owner c == some k then none else some (.inr (c,⟨8,.start k⟩))
  let actual := a.handoff b 8 [2]
  actual == stops ++ [.inl 2] ++ starts &&
    [0,1,2,3].all fun c =>
      (actual.filterMap (LoopCommand.select c)).foldlM LoopCommand.step (a.owner c) ==
        some (b.owner c)

private def overlap : Window := ⟨4,8,by decide⟩
private def mix := menu.crossfade level overlap

#guard mix.voices.length == 5
#guard mix.sample 3 == [(1,10,1),(2,20,1),(3,30,1)]
#guard mix.sample 4 == [(1,10,1),(2,20,1),(3,30,1),(3,31,0),(4,40,0)]
#guard mix.sample 5 == [(1,10,3/4),(2,20,1),(3,30,3/4),(3,31,1/4),(4,40,1/4)]
#guard mix.sample 8 == [(2,20,1),(3,31,1),(4,40,1)]
#guard (mix.isolate 2).sample 6 == [(2,20,1)]
#guard (mix.isolate 5).voices.isEmpty
#guard (menu.crossfade level ⟨0,1,by decide⟩).sample 1 == mix.sample 8
#guard (silent.crossfade silent overlap).voices.isEmpty

-- Check the voice budget against the union of channel/key pairs.
#guard (List.range 54).all fun i => (List.range 54).all fun j =>
  let a := scene i
  let b := scene j
  let plan := a.crossfade b overlap
  let pairs := (a.entries ++ b.entries).eraseDups
  plan.voices.length == pairs.length &&
    (plan.sample 3).length == a.entries.length &&
    (plan.sample 8).length == b.entries.length &&
    [4,5,6,7].all fun t =>
      let playing := plan.sample t
      playing.length == pairs.length &&
        pairs.all fun (c,k) =>
          let gain : Rat := if a.owner c == some k then
              if b.owner c == some k then 1 else (8 - t : Nat) / (4 : Rat)
            else (t - 4 : Nat) / (4 : Rat)
          playing.contains (c,k,gain)

private def song (key : Nat) : LoopScene Nat Nat := ⟨[(0,key)]⟩
private def songs := (song 1).crossfade (song 2) overlap
private def back := songs.retarget (song 1) ⟨5,9,by decide⟩
#guard back.sample 5 == [(0,1,3/4),(0,2,1/4)]
#guard back.sample 7 == [(0,1,7/8),(0,2,1/8)]
#guard back.sample 9 == [(0,1,1)]
#guard (songs.retarget (song 1) overlap).voices == [(0,1)]

private def third := songs.retarget (song 3) ⟨5,9,by decide⟩
#guard third.sample 7 == [(0,1,3/8),(0,2,1/8),(0,3,1/2)]
#guard (third.retarget silent ⟨7,9,by decide⟩).sample 8 ==
  [(0,1,3/16),(0,2,1/16),(0,3,1/4)]
#guard (third.retarget silent ⟨7,9,by decide⟩).sample 9 == []

-- Retarget before, during and after the previous fade. Include a second interruption.
#guard (List.range 11).all fun t =>
  let w : Window := ⟨t,t+4,by omega⟩
  [silent,song 1,song 2,song 3].all fun dest =>
    let a := songs.retarget dest w
    (List.range 5).all fun elapsed =>
      let u := t+elapsed
      [silent,song 1,song 2,song 3].all fun last =>
        let b := a.retarget last ⟨u,u+2,by omega⟩
        (b.sample u).length == b.voices.length &&
          [1,2,3].all fun k =>
            LoopMix.level (a.sample t) (0,k) == LoopMix.level (songs.sample t) (0,k) &&
            LoopMix.level (b.sample u) (0,k) == LoopMix.level (a.sample u) (0,k) &&
            b.gain (u+1) (0,k) == (a.gain u (0,k) + (if last.owner 0 == some k then 1 else 0))/2 &&
            b.gain (u+2) (0,k) == (if last.owner 0 == some k then 1 else 0)


-- At tick 4 the title has played 12 ticks. The incoming song ignores old offsets.
private def player := songs.playback (fun _ _ => ⟨12,false⟩)
#guard player.sample 3 == []
#guard player.cursor? 3 (0,1) == none
#guard player.sample 4 == [(0,1,1,⟨12,false⟩),(0,2,0,⟨0,false⟩)]
#guard (player.retarget (song 1) ⟨3,5,by decide⟩).isNone
#guard (player.retarget (song 1) ⟨7,9,by decide⟩).any fun next =>
  next.sample 8 == [(0,1,5/8,⟨16,false⟩),(0,2,3/8,⟨4,false⟩)] &&
    (next.cursor? 9 (0,1)).map (fun c => (c.phase 8).val) == some 1
#guard (player.retarget (song 1) ⟨8,10,by decide⟩).any fun next =>
  next.cursor? 8 (0,1) == some ⟨0,false⟩ &&
    next.cursor? 8 (0,2) == some ⟨4,false⟩ &&
    next.cursor? 10 (0,2) == none
#guard let frozen := songs.playback (fun _ _ => ⟨42,true⟩)
  (frozen.retarget (song 1) ⟨5,10,by decide⟩).any fun next =>
    next.cursor? 20 (0,1) == some ⟨42,true⟩ &&
      next.cursor? 8 (0,2) == some ⟨4,false⟩

-- Compare two interruptions with per-voice offsets computed directly from the two cuts.
#guard (List.range 9).all fun n =>
  let cut := 4+n
  (player.retarget (song 3) ⟨cut,cut+4,by omega⟩).any fun first =>
    (List.range 7).all fun m =>
      let again := cut+m
      (first.retarget (song 1) ⟨again,again+4,by omega⟩).any fun last =>
        (List.range 7).all fun elapsed =>
          let t := again+elapsed
          let kept := n < 4 && m < 4
          let origin := if kept then 12+n+m else 0
          last.cursor? t (0,1) == some ⟨origin+elapsed,false⟩ &&
            last.cursor? t (0,3) == (if m > 0 && elapsed < 4 then some ⟨m+elapsed,false⟩ else none) &&
            last.cursor? t (0,2) ==
              (if n > 0 && m < 4 && elapsed < 4 then some ⟨n+m+elapsed,false⟩ else none)

#guard (Audio.loopWindow? 8 4 4).isNone
#guard (Audio.loopWindow? 8 6 4).isNone
#guard (Audio.loopWindow? 8 4 9).isNone
#guard (Audio.loopWindow? 0 0 1).isNone
#guard (Audio.loopWindow? 5 4 5).any fun w =>
  w.loopTick 1000000000000 == 4
#guard (Audio.loopWindow? 12 3 8).any fun w =>
  (List.range 14).map w.loopTick == [0,1,2,3,4,5,6,7,3,4,5,6,7,3] &&
  (player.retarget (song 1) ⟨7,9,by decide⟩).any fun back =>
    (back.cursor? 9 (0,1)).map (fun c => w.loopTick c.ticks) == some 7 &&
    (back.cursor? 10 (0,1)).map (fun c => w.loopTick c.ticks) == some 3 &&
    (player.retarget (song 1) ⟨8,10,by decide⟩).any fun fresh =>
      (fresh.cursor? 9 (0,1)).map (fun c => w.loopTick c.ticks) == some 1

-- Compare direct seeking with a player that jumps at the exclusive stop.
#guard (List.range 8).all fun first =>
  (List.range 8).all fun extra =>
    let stop := first + extra + 1
    (Audio.loopWindow? stop first stop).any fun w =>
      let result := (List.range 64).foldl (fun (ok,pos) t =>
        (ok && w.loopTick t == pos, if pos + 1 == stop then first else pos + 1)) (true,0)
      result.1

private def secondVoice (c k : Nat) := c == 0 && k == 2

#guard (player.setPaused 3 secondVoice true).isNone
#guard (player.setPaused 4 secondVoice true).any fun held =>
  held.sample 6 == [(0,1,1/2,⟨14,false⟩),(0,2,1/2,⟨0,true⟩)] &&
  held.sample 8 == [(0,2,1,⟨0,true⟩)] &&
  (held.setPaused 12 secondVoice false).any fun resumed =>
    resumed.sample 11 == [] && resumed.cursor? 11 (0,2) == none &&
    resumed.sample 15 == [(0,2,1,⟨3,false⟩)] &&
    (resumed.setPaused 11 secondVoice true).isNone &&
    (resumed.retarget (song 1) ⟨11,14,by decide⟩).isNone &&
    (resumed.setPaused 12 secondVoice true).any fun same =>
      same.cursor? 15 (0,2) == some ⟨0,true⟩

#guard (player.setPaused 6 (fun _ k => k == 1) true).any fun held =>
  (held.retarget (song 1) ⟨7,9,by decide⟩).any fun early =>
    early.cursor? 9 (0,1) == some ⟨14,true⟩ &&
    (early.setPaused 9 (fun _ _ => true) false).any fun back =>
      back.cursor? 12 (0,1) == some ⟨17,false⟩ &&
      (held.retarget (song 1) ⟨8,10,by decide⟩).any fun late =>
        late.cursor? 9 (0,1) == some ⟨1,false⟩

-- Pausing one channel leaves another copy of the same track running.
#guard let both : LoopScene Nat Nat := ⟨[(0,2),(1,2)]⟩
  let voices := (both.crossfade both ⟨4,8,by decide⟩).playback
  (List.range 8).all fun delay =>
    (voices.setPaused (4+delay) secondVoice true).any fun held =>
      (List.range 8).all fun duration =>
        let restart := 4+delay+duration
        (held.setPaused restart secondVoice false).any fun running =>
          (List.range 8).all fun elapsed =>
            running.cursor? (restart+elapsed) (0,2) == some ⟨delay+elapsed,false⟩ &&
            running.cursor? (restart+elapsed) (1,2) ==
              some ⟨delay+duration+elapsed,false⟩

private def sectionLoop : Window := ⟨1,4,by decide⟩
private def beats : Timeline Nat Nat := [⟨3,9⟩,⟨0,5⟩,⟨1,7⟩,⟨1,6⟩,⟨4,8⟩]

#guard player.events (0,1) sectionLoop beats 0 (10^12) == [⟨4,9⟩,⟨5,7⟩,⟨5,6⟩,⟨7,9⟩]
#guard player.events (0,2) sectionLoop beats 2 6 == [⟨4,5⟩,⟨5,7⟩,⟨5,6⟩]
#guard player.events (0,3) sectionLoop beats 0 (10^12) == []
#guard (player.setPaused 5 secondVoice true).any fun held =>
  held.events (0,2) sectionLoop beats 0 (10^12) == [] &&
  (held.setPaused 10 secondVoice false).any fun back =>
    back.events (0,2) sectionLoop beats 0 13 == [⟨10,7⟩,⟨10,6⟩,⟨12,9⟩]

private def compareEvents (play : LoopPlayback Nat Nat) (a b : Nat) : Bool :=
  [1,2,3].all fun k =>
    let expected := (List.range' a (b-a)).flatMap fun t =>
      match play.cursor? t (0,k) with
      | none => []
      | some c => if c.paused then [] else
        (beats.filter (·.atTime == sectionLoop.loopTick c.ticks)).map fun m => Timed.mk t m.event
    play.events (0,k) sectionLoop beats a b == expected

#guard (List.range 7).all fun i =>
  let cut := 4+i
  (player.retarget (song 3) ⟨cut,cut+3,by omega⟩).any fun next =>
    (List.range 6).all fun j =>
      (next.setPaused (cut+j) secondVoice true).any fun held =>
        (List.range 6).all fun a =>
          (List.range 8).all fun b => compareEvents held (cut+a) (cut+2*b)

private def pausedHistory : Option (LoopHistory Nat Nat) := do
  let h ← player.history.setPaused 5 secondVoice true
  let h ← h.setPaused 10 secondVoice false
  let h ← h.retarget (song 1) ⟨12,15,by decide⟩
  return h

#guard pausedHistory.any fun h =>
  (h.snapshot? 3).isNone && h.cursor? 5 (0,2) == some ⟨1,true⟩ &&
  h.cursor? 10 (0,2) == some ⟨1,false⟩ &&
  h.cursor? 15 (0,2) == none &&
  h.events (0,2) sectionLoop beats 0 (10^12) ==
    [⟨4,5⟩,⟨10,7⟩,⟨10,6⟩,⟨12,9⟩,⟨13,7⟩,⟨13,6⟩] &&
  (h.retarget (song 3) ⟨11,14,by decide⟩).isNone &&
  (h.setPaused 11 secondVoice false).isNone

-- Compare one history query to a manual split, including simultaneous commands.
#guard (List.range 6).all fun i =>
  let pause := 4+i
  (player.history.setPaused pause secondVoice true).any fun held =>
    (List.range 5).all fun j =>
      let cut := pause+j
      (held.retarget (song 3) ⟨cut,cut+3,by omega⟩).any fun fade =>
        (List.range 5).all fun k =>
          let resume := cut+k
          (fade.setPaused resume secondVoice false).any fun back =>
            [1,2,3].all fun id =>
              let read := fun (p : LoopPlayback Nat Nat) => p.events (0,id) sectionLoop beats
              back.events (0,id) sectionLoop beats 0 24 ==
                read player 0 pause ++ read held.latest pause cut ++
                read fade.latest cut resume ++ read back.latest resume 24

private def longLog : Bool := Id.run do
  let mut log : SnapshotLog (fun n : Nat => n) := .start 0
  for i in [1:100001] do
    let some next := log.push? i | return false
    log := next
  let read := fun (n a b : Nat) =>
    if n % 25000 == 0 && a ≤ n && n < b then [Timed.mk n n] else []
  let checked := log.withIndex fun idx => Id.run do
    for i in [0:100001] do
      if idx.snapshot? i != some i then return false
      if idx.events read i (i+1) != read i i (i+1) then return false
    return true
  return checked && (log.push? 1).isNone && log.snapshot? 0 == some 0 &&
    (log.events read 0 100001).map (·.event) == [0,25000,50000,75000,100000]

#guard longLog

-- Compare seeks before the first command, on replacements and after the last fade.
#guard pausedHistory.any fun h =>
  (h.setPaused 12 (fun _ _ => true) true).any fun held =>
    (held.setPaused 12 secondVoice false).any fun final =>
      let idx := final.index
      (List.range 20).all fun a =>
        [1,2,3].all fun id =>
          idx.cursor? a (0,id) == final.cursor? a (0,id) &&
          (List.range 20).all fun b =>
            idx.events (0,id) sectionLoop beats a b ==
              final.events (0,id) sectionLoop beats a b

-- Same-tick replacement and a branch leave the original index usable.
#guard let base : SnapshotLog (fun p : Nat × Nat => p.1) := .start (2,0)
  let idx := base.index
  (idx.extend? [(4,1),(4,2),(9,3)]).any fun grown =>
    grown.snapshot? 1 == none && grown.snapshot? 3 == some (2,0) &&
    grown.snapshot? 4 == some (4,2) && grown.snapshot? 9 == some (9,3) &&
    (grown.extend? [(10,4),(8,5)]).isNone &&
    idx.snapshot? 9 == some (2,0) && grown.toLog.latest == (9,3) &&
    (idx.push? (2,6)).any fun branch => branch.snapshot? 9 == some (2,6)

#guard let base : SnapshotLog (fun n : Nat => n) := .start 0
  (base.index.extend? (List.range' 1 100000)).any fun idx =>
    idx.snapshot? 0 == some 0 && idx.snapshot? 50000 == some 50000 &&
    idx.snapshot? 100001 == some 100000 && (idx.push? 99999).isNone

private def liveHistory : Option (LoopHistory.Index Nat Nat) := do
  let h ← player.history.index.setPaused 5 secondVoice true
  let h ← h.setPaused 10 secondVoice false
  h.retarget (song 1) ⟨12,15,by decide⟩

#guard liveHistory.any fun live =>
  (live.retarget (song 3) ⟨11,17,by decide⟩).isNone &&
  (live.setPaused 11 secondVoice true).isNone &&
  pausedHistory.any fun plain =>
    (List.range 18).all fun a =>
      [1,2,3].all fun id =>
        live.cursor? a (0,id) == plain.cursor? a (0,id) &&
        live.toHistory.cursor? a (0,id) == plain.cursor? a (0,id) &&
        (List.range 18).all fun b =>
          live.events (0,id) sectionLoop beats a b == plain.events (0,id) sectionLoop beats a b

-- An unfinished fade continues. The discarded resume and retarget never run.
#guard pausedHistory.any fun h =>
  (h.fork? 3).isNone && (h.index.fork? 3).isNone && (h.index.forkIndexed? 3).isNone &&
  ((h.index.fork? 5).any fun plain =>
    (plain.setPaused 7 secondVoice false).any fun changed =>
      changed.cursor? 15 (0,2) == some ⟨9,false⟩ &&
      changed.events (0,2) sectionLoop beats 0 9 == [⟨4,5⟩,⟨7,7⟩,⟨7,6⟩]) &&
  (h.index.forkIndexed? 5).any fun branch =>
    branch.cursor? 8 (0,1) == none &&
    branch.cursor? 15 (0,2) == some ⟨1,true⟩ &&
    (branch.setPaused 7 secondVoice false).any fun changed =>
      changed.cursor? 15 (0,2) == some ⟨9,false⟩ &&
      h.cursor? 15 (0,2) == none &&
      changed.events (0,2) sectionLoop beats 0 9 == [⟨4,5⟩,⟨7,7⟩,⟨7,6⟩]

#guard pausedHistory.any fun h =>
  let idx := h.index
  (List.range 16).all fun n =>
    let cut := 4+n
    (idx.fork? cut).any fun branch =>
    (idx.forkIndexed? cut).any fun indexed =>
      (List.range 22).all fun t =>
        [1,2].all fun id =>
          let expected := (h.snapshot? (min cut t)).bind (·.cursor? t (0,id))
          branch.cursor? t (0,id) == expected && indexed.cursor? t (0,id) == expected &&
          indexed.events (0,id) sectionLoop beats t (cut+1) ==
            branch.events (0,id) sectionLoop beats t (cut+1) &&
          branch.events (0,id) sectionLoop beats t (cut+1) ==
            h.events (0,id) sectionLoop beats t (cut+1)

#guard let base : SnapshotLog (fun n : Nat => n) := .start 0
  (base.index.extend? (List.range' 1 100000)).any fun idx =>
    (List.range 1000).all fun i =>
      let cut := i * 97
      (idx.fork? cut).any fun branch =>
        branch.latest == cut && branch.snapshot? 100000 == some cut &&
        (branch.push? (cut+1)).isSome

end GamelibTest.LoopScene
