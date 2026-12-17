import Gamelib.Time.LiveMix

open Gamelib VoicePool GainMix

private def voice : Voice Nat := ⟨0,0,⟨0,12,by decide⟩⟩
private def ds := [(voice,10)]
private def fade (_ : Voice Nat) : Fade := ⟨8,4⟩
private def level (s : Rat) (_ : Voice Nat) := s
private def updates : Timeline Nat Rat := [⟨10,2⟩,⟨2,0⟩,⟨6,1/2⟩,⟨6,1⟩]
private def w := voice.slot
#guard liveTotal ds fade level 1 updates 5 == 0
#guard liveTotal ds fade level 1 updates 6 == 3/4
#guard liveTotal ds fade level 1 updates 10 == 0
#guard livePeak ds fade level 1 updates w == (8,1)
#guard liveFirstExcess ds fade level 1 updates w (fun _ => 1) == none
#guard liveFirstExcess ds fade level 1 updates w (fun _ => 3/4) == some 7
#guard liveFirstExcess ds fade level 1 updates w (fun _ => 1/2) == some 6
#guard liveFirstExcess ds (fun _ => {}) (fun _ _ => 1) (2 : Rat) [⟨4,1/2⟩] w id == some 4
#guard livePeak [] fade level 1 updates ⟨3,7,by decide⟩ == (3,0)
#guard livePeak ds (fun _ => {}) level 0 [⟨1,1⟩,⟨2,0⟩,⟨3,1⟩] w == (1,1)
#guard livePeak ds fade level 0 [⟨9,2⟩] ⟨10,10^12,by decide⟩ == (10,0)

private def compare (a b : Nat) :=
  let mix := [(voice,10),({voice with index := 1, task := 1, slot := ⟨2,11,by decide⟩},9)]
  let volume := fun (s : Rat) (v : Voice Nat) => if v.task == 0 then s else 1-s
  let changes : Timeline Nat Rat := [⟨a,1/2⟩,⟨b,0⟩,⟨a,3/4⟩]
  let query : Window := ⟨1,11,by decide⟩
  let ticks := List.range' 1 10
  let score := liveTotal mix fade volume 1 changes
  let peak := livePeak mix fade volume 1 changes query
  ticks.maxOn? score == some peak.1 && score peak.1 == peak.2 &&
    liveFirstExcess mix fade volume 1 changes query (fun _ => 2/3) ==
      ticks.find? (fun t => 2/3 < score t)

#guard (List.range 13).all fun a => (List.range 13).all (compare a)

private def splitLevels : Timeline Nat Rat := [⟨3,0⟩,⟨7,1/2⟩,⟨8,1⟩]
private def spans := liveRuns (fun _ => {}) level 1 splitLevels (voice,10) (1/2) w
#guard spans.map (fun s => (s.start,s.stop)) == [(0,3),(7,10)]
#guard Window.totalTicks spans == 6
#guard Window.continuous spans 3
#guard !Window.continuous spans 4
#guard Window.meetsDuration spans 6 3
#guard !Window.meetsDuration spans 6 4
#guard !Window.meetsDuration spans 7 3
#guard Window.continuous [] 0
#guard Window.meetsDuration [] 0 0
#guard !Window.meetsDuration [] 1 0
#guard !Window.meetsDuration [] 0 1
#guard Window.totalTicks (liveRuns fade level 0 [] (voice,10) 0 w) == 10
#guard Window.totalTicks (liveRuns fade level 1 [] (voice,0) 0 w) == 0
#guard Window.totalTicks (liveRuns fade level 1 updates (voice,10) (3/4) ⟨7,11,by decide⟩) == 3

private def compareRuns (a n : Nat) :=
  let changes : Timeline Nat Rat := [⟨a,1/2⟩,⟨4,0⟩,⟨7,1⟩,⟨a,3/4⟩]
  let ws := liveRuns fade level 1 changes (voice,n) (1/2) w
  let heard := fun t => t < n && (1/2 : Rat) ≤
    (fade voice).scaledGain w (Timed.valueAt 1 changes t) t
  let ticks := List.range 12
  Window.totalTicks ws == (ticks.filter heard).length &&
    (List.range 13).all fun need =>
      Window.continuous ws need == ticks.any fun t =>
        t+need ≤ 12 && (List.range' t need).all heard

#guard (List.range 13).all fun a => (List.range 13).all (compareRuns a)
private def huge : Voice Nat := ⟨0,0,⟨0,10^12,by decide⟩⟩
#guard Window.totalTicks (liveRuns (fun _ => {}) level 1 [⟨10^6,0⟩,⟨10^9,1⟩]
  (huge,10^12) (1/2) huge.slot) == 10^12-10^9+10^6
