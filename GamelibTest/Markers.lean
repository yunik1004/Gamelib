import Gamelib.Presentation.Markers
import Gamelib.Time.PlaybackRate
import Gamelib.Time.PausePlan

namespace GamelibTest.Markers
open Gamelib Gamelib.Animation

private def idle : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
private def source : Timeline Nat Nat := [⟨2,7⟩,⟨0,4⟩,⟨2,3⟩,⟨2,7⟩,⟨3,5⟩]

private def run (looping : Bool) (cut : Option Nat) (a b : Nat) : Option (Timeline Nat Nat) := do
  let clip ← idle.prepare 4
  let markers ← (clip.markers source).toOption
  let l : Layer Unit := {
    clip, slot := ⟨1,10^15,by decide⟩, mode := .override, looping, cut
    weight := 0, mask := fun _ => false }
  return l.events markers a b

#guard run true none 0 6 == some [⟨1,4⟩,⟨3,7⟩,⟨3,3⟩,⟨3,7⟩,⟨4,5⟩,⟨5,4⟩]
#guard run true (some 3) 0 (10^15) == some [⟨1,4⟩]
#guard run false none 4 (10^15) == some [⟨4,5⟩]
#guard run true none (10^12) (10^12+2) == some [⟨10^12,5⟩,⟨10^12+1,4⟩]
#guard run true none 3 3 == some []
#guard run true none 6 2 == some []
#guard run true (some 0) 0 (10^15) == some []

#guard match idle.prepare 4 with
  | none => false
  | some c => match c.markers [⟨4,1⟩,⟨0,2⟩,⟨6,3⟩] with
    | .error bad => bad == [⟨4,1⟩,⟨6,3⟩]
    | .ok _ => false

private def compare (n : Nat) : Bool := Id.run do
  let duration := n%5+1
  let some clip := idle.prepare duration | return false
  let raw := source.filter (·.atTime < duration)
  let .ok markers := clip.markers raw | return false
  let l : Layer Unit := {
    clip, slot := ⟨2,16,by decide⟩, mode := .additive, looping := n/5%2 == 0
    cut := some (n/10%19) }
  let start := n/190%19
  let stop := n/3610%19
  let expected := (List.range' start (stop-start)).flatMap fun t =>
    raw.filterMap fun m =>
      if (l.localTick t).map Fin.val == some m.atTime then some (Timed.mk t m.event) else none
  return l.events markers start stop == expected &&
    l.eventCount markers start stop == expected.length

#guard (List.range 68590).all compare

-- Count repeats without constructing the emitted list.
#guard Id.run do
  let some clip := idle.prepare 4 | return false
  let .ok markers := clip.markers source | return false
  let l : Layer Unit := {
    clip, slot := ⟨0,4*10^50,by decide⟩, mode := .override, looping := true }
  return l.eventCount markers 0 (4*10^50) == 5*10^50 &&
    l.eventCount markers (4*10^50-2) (4*10^50+1) == 4 &&
    l.eventCount (List.replicate 100000 ⟨⟨0,clip.positive⟩,()⟩) 0 8 == 200000

private def crossfade (reverse : Bool) (cut : Option Nat) : Option (Timeline Nat Nat) := do
  let c ← idle.prepare 2
  let a ← (c.markers [⟨0,1⟩]).toOption
  let b ← (c.markers [⟨0,2⟩,⟨0,3⟩,⟨0,2⟩]).toOption
  let walk : Layer Unit := {
    clip := c, slot := ⟨0,8,by decide⟩, mode := .override, looping := true, fade := ⟨0,4⟩ }
  let run : Layer Unit := {
    clip := c, slot := ⟨4,12,by decide⟩, mode := .override, looping := true, fade := ⟨4,0⟩, cut }
  let xs : List (MarkerTrack Unit Nat) := [⟨walk,a⟩,⟨run,b⟩]
  return MarkerTrack.events (if reverse then xs.reverse else xs) 4 10

#guard crossfade false none == some [⟨4,1⟩,⟨6,1⟩,⟨8,2⟩,⟨8,3⟩,⟨8,2⟩]
#guard crossfade true none == some [⟨4,1⟩,⟨6,2⟩,⟨6,3⟩,⟨6,2⟩,⟨8,2⟩,⟨8,3⟩,⟨8,2⟩]
#guard crossfade true (some 6) == some [⟨4,1⟩,⟨6,1⟩]

private def silent : Bool := Id.run do
  let some clip := idle.prepare 4 | return false
  let .ok ms := clip.markers source | return false
  let mute : Layer Unit := {
    clip, slot := ⟨0,10^15,by decide⟩, mode := .override, looping := true, weight := 0 }
  let off : MarkerTrack Unit Nat := ⟨mute,ms⟩
  let a : MarkerTrack Unit Nat := ⟨{mute with weight := 1,valid := by decide +kernel},[]⟩
  let b : MarkerTrack Unit Nat := ⟨{mute with weight := 1/2,valid := by decide +kernel},ms⟩
  return (MarkerTrack.events [off] 0 (10^15)).isEmpty &&
    (MarkerTrack.events [b,a] 0 12).isEmpty &&
    MarkerTrack.leader [b,a] 5 == some 1 && MarkerTrack.leader [off] 5 == none

#guard silent

private def compareTracks (n : Nat) : Bool := Id.run do
  let some clip := idle.prepare 4 | return false
  let .ok first := clip.markers source | return false
  let raw := [Timed.mk 1 9,⟨2,8⟩]
  let .ok second := clip.markers raw | return false
  let a : Layer Unit := {
    clip, slot := ⟨1,10,by decide⟩, mode := .additive, looping := true,
    fade := ⟨0,n%7⟩, weight := 1/2 }
  let b : Layer Unit := {
    clip, slot := ⟨3,14,by decide⟩, mode := .override, looping := n/49%2 == 0,
    fade := ⟨n/7%7,0⟩, cut := some (n/98%16) }
  let xs : List (MarkerTrack Unit Nat) := [⟨a,first⟩,⟨b,second⟩]
  let expected := (List.range 16).flatMap fun t =>
    let left := a.fade.gain a.slot t / 2
    let right := if (b.localTick t).isSome then b.fade.gain b.slot t else 0
    let (layer,keys) := if left < right then (b,raw) else (a,source)
    if left == 0 && right == 0 then [] else
      keys.filterMap fun m =>
        if (layer.localTick t).map Fin.val == some m.atTime then some (Timed.mk t m.event) else none
  return MarkerTrack.events xs 0 16 == expected &&
    MarkerTrack.events xs 0 7 ++ MarkerTrack.events xs 7 16 == expected

#guard (List.range 1568).all compareTracks

private def stacked (n : Nat) : Bool := Id.run do
  let some clip := idle.prepare 8 | return false
  let xs := (List.range n).filterMap fun i => do
    let raw := (List.range 12).map fun k => Timed.mk ((k*5+i)%8) (i,k%4)
    let marks ← (clip.markers raw).toOption
    let layer : Layer Unit := {
      clip, slot := ⟨i,48+i,by omega⟩, mode := .override, looping := true
      fade := ⟨16-i,i+3⟩, cut := some (42-i)
      weight := if i%3 == 1 then 1 else 1/2
      valid := by split <;> decide +kernel }
    return MarkerTrack.mk layer marks
  let direct := (List.range 64).flatMap fun t =>
    let scores := xs.map (·.strength t)
    match scores.max? with
    | none => []
    | some peak =>
      if peak ≤ 0 then [] else
        match xs.find? (fun x => x.strength t == peak) with
        | none => []
        | some x => x.markers.filterMap fun m =>
          if x.layer.localTick t == some m.atTime then some (Timed.mk t m.event) else none
  return MarkerTrack.events xs 0 64 == direct &&
    MarkerTrack.events xs 0 18 ++ MarkerTrack.events xs 18 64 == direct

#guard (List.range 17).all stacked


#guard PlaybackRate.ofTicks? 0 1 == none
#guard PlaybackRate.ofTicks? 1 0 == none
#guard PlaybackRate.ofTicks? 3 2 == some (.mk 3 2)

private def atRate (r : PlaybackRate) (a b : Nat) : Option (Timeline Nat Nat) := do
  let clip ← idle.prepare 4
  let markers ← (clip.markers source).toOption
  let l : Layer Unit := {
    clip, slot := ⟨1,10^15,by decide⟩, mode := .override, looping := true }
  return r.events (l.events markers) a b

#guard atRate (.mk 1 1) 0 25 == run true none 0 25
#guard atRate (.mk 2 1) 0 3 == some [⟨1,4⟩,⟨2,7⟩,⟨2,3⟩,⟨2,7⟩,⟨2,5⟩]
#guard atRate (.mk 1 2) 2 3 == some [⟨2,4⟩]
#guard atRate (.mk 1 2) 3 4 == some []
#guard atRate (.mk 3 2) 4 2 == some []
#guard atRate (.mk 3 2) 2 2 == some []
#guard atRate (.mk 2 1) (10^12) (10^12+1) ==
  some [⟨10^12,7⟩,⟨10^12,3⟩,⟨10^12,7⟩,⟨10^12,5⟩]

private def checkRate (r : PlaybackRate) : Bool := Id.run do
  let some clip := idle.prepare 4 | return false
  let .ok markers := clip.markers source | return false
  let l : Layer Unit := {
    clip, slot := ⟨0,17,by decide⟩, mode := .override, looping := true, cut := some 15 }
  let all := l.events markers 0 17
  for t in List.range 40 do
    let expected := all.filterMap fun e =>
      if e.atTime ≤ r.sourceAt t && (t == 0 || r.sourceAt (t-1) < e.atTime)
      then some (Timed.mk t e.event) else none
    if r.events (l.events markers) t (t+1) != expected then return false
  return true

#guard ([.mk 1 2,.mk 2 1,.mk 3 2,.mk 2 3,.mk 100 1] : List PlaybackRate).all checkRate

private def half : PlaybackRate := .mk 1 2
private def fast : PlaybackRate := .mk 3 2
private def switched := half.clock.change 1 fast

#guard switched.position 1 == 1/2
#guard switched.position 2 == 2
#guard (List.range 6).map switched.due == [0,2,2,3,4,4]
#guard (switched.change 0 half).position (10^12) == 5*10^11
#guard (switched.change 1 half).position 2 == 1
#guard (half.clock.change (10^12+1) fast).due (5*10^11+2) == 10^12+2

private def checkChanges (a b : Nat) : Bool := Id.run do
  let some clip := idle.prepare 4 | return false
  let .ok markers := clip.markers source | return false
  let l : Layer Unit := {
    clip, slot := ⟨0,20,by decide⟩, mode := .override, looping := true, cut := some 17 }
  let c := (half.clock.change a (.mk 5 3)).change b (.mk 2 3)
  let all := l.events markers 0 20
  let mut sixths := 0
  let mut first := 0
  let mut expected := []
  for t in List.range 32 do
    let now := sixths / 6
    if c.sourceAt t != now then return false
    let batch := all.filterMap fun e =>
      if first ≤ e.atTime && e.atTime ≤ now then some (Timed.mk t e.event) else none
    if c.events (l.events markers) t (t+1) != batch then return false
    expected := expected ++ batch
    first := now + 1
    sixths := sixths + (if t ≥ b then 4 else if t ≥ a then 10 else 3)
  return c.events (l.events markers) 0 32 == expected

#guard (List.range 12).all fun a => (List.range 12).all (checkChanges a)

example (c : PlaybackClock) (l : Layer Unit) (m : Timeline (Fin l.clip.duration) Nat)
    (r : PlaybackRate) (b : Nat) :
    (c.change b r).events (l.events m) 0 (b+1) = c.events (l.events m) 0 (b+1) :=
  c.events_before _ (l.events_inside m) b r _ _ (Nat.zero_le _) (Nat.le_refl _)

private def stopped : Option (Timeline Nat Nat) := do
  let clip ← idle.prepare 4
  let markers ← (clip.markers source).toOption
  let l : Layer Unit := {
    clip, slot := ⟨0,20,by decide⟩, mode := .override, looping := true, cut := some 4 }
  let p := PausePlan.prepare [⟨2,6,by decide⟩,⟨1,3,by decide⟩]
  let c := p.index.apply (PlaybackRate.mk 1 1).clock
  return c.events (l.events markers) 0 2 ++ c.events (l.events markers) 2 7 ++
    c.events (l.events markers) 7 20

#guard stopped == some [⟨0,4⟩,⟨7,7⟩,⟨7,3⟩,⟨7,7⟩,⟨8,5⟩]

example (c : PlaybackClock) (p : PausePlan) (xs : List (MarkerTrack Unit Nat))
    (a b : Nat) (le : a ≤ b) (h : ∀ t, a ≤ t → t < b → p.paused t) :
    (p.apply c).events (MarkerTrack.events xs) (a+1) (b+1) = [] :=
  p.events_hold c _ (MarkerTrack.events_inside xs) a b le h

private def region : Window := ⟨2,4,by decide⟩
#guard region.loopEventCount source 0 (2+2*10^50) == 1+4*10^50
#guard region.loopEvents source 0 5 ==
  [⟨0,4⟩,⟨2,7⟩,⟨2,3⟩,⟨2,7⟩,⟨3,5⟩,⟨4,7⟩,⟨4,3⟩,⟨4,7⟩]
#guard region.loopEvents source (10^12) (10^12+1) ==
  [⟨10^12,7⟩,⟨10^12,3⟩,⟨10^12,7⟩]
#guard region.loopEvents [⟨4,1⟩,⟨5,2⟩] 0 (10^12) == []
#guard (PlaybackRate.mk 3 1).events (region.loopEvents source) 1 2 ==
  [⟨1,7⟩,⟨1,3⟩,⟨1,7⟩,⟨1,5⟩]

-- Sample each tick independently, including empty and reversed queries.
#guard (List.range 5).all fun first =>
  (List.range 5).all fun extra =>
    let w : Window := ⟨first,first+extra+1,by omega⟩
    (List.range 16).all fun a =>
      (List.range 16).all fun b =>
        let expected := (List.range' a (b-a)).flatMap fun t =>
          (source.filter (·.atTime == w.loopTick t)).map fun m => Timed.mk t m.event
        w.loopEvents source a b == expected && w.loopEventCount source a b == expected.length

example (c : PlaybackClock) (p : PausePlan) (a b : Nat) (le : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → p.paused t) :
    (p.apply c).events (region.loopEvents source) (a+1) (b+1) = [] :=
  p.events_hold c _ (region.loopEvents_inside source) a b le h

#guard Window.loopEventCount ⟨0,2,by decide⟩ (List.replicate 100000 ⟨1,()⟩) 0 2 == 100000

end GamelibTest.Markers
