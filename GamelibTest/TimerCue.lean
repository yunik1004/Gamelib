import Gamelib.Presentation.TimerCue

open Gamelib
namespace TimerCueTest

-- A late event blocks subsequent entries, even if their timestamps are earlier.
#guard Timed.drain [⟨1,"a"⟩,⟨3,"b"⟩,⟨0,"c"⟩] 1 == ([⟨1,"a"⟩],[⟨3,"b"⟩,⟨0,"c"⟩])
#guard Timed.drain ([] : Timeline Nat Nat) 0 == ([],[])
#guard (List.range 256).all fun code =>
  let queue : Timeline Nat Nat := (List.range 4).map fun i => ⟨code / 4^i % 4,i⟩
  (List.range 5).all fun now =>
    let split := queue.findIdx fun e => now < e.atTime
    Timed.drain queue now == (queue.take split,queue.drop split)

def fmt : TimerFormat := { ticksPerSecond := 2, places := 1 }
def idx := (PausePlan.prepare [⟨1,6,by decide⟩,⟨5,8,by decide⟩]).index
def cues : List (TimerFormat.Cue String) :=
  [⟨0,"end"⟩,⟨10,"flash"⟩,⟨20,"start"⟩,⟨14,"ding"⟩,⟨10,"flash"⟩,⟨30,"ready"⟩]
def events := fmt.scheduleCues idx 3 4 cues

#guard events == [⟨3,"start"⟩,⟨3,"ready"⟩,⟨10,"flash"⟩,⟨10,"ding"⟩,⟨10,"flash"⟩,⟨12,"end"⟩]
#guard (Timed.drain events 3).1 == [⟨3,"start"⟩,⟨3,"ready"⟩]
#guard Timed.between events 3 8 == []
#guard Timed.between events 10 10 == []
#guard Timed.between events 12 3 == []
#guard Timed.drain (Timed.drain events 10).2 12 == ([⟨12,"end"⟩],[])
#guard fmt.scheduleCues idx 3 0 cues == cues.map (fun c => ⟨3,c.event⟩)
#guard fmt.scheduleCues (PausePlan.prepare [⟨1,10^12,by decide⟩]).index 0 2
  [⟨5,1⟩,⟨0,2⟩] == [⟨1,1⟩,⟨10^12+1,2⟩]

def marks : List (TimerFormat.Cue Nat) :=
  [⟨0,0⟩,⟨5,1⟩,⟨2,2⟩,⟨10,3⟩,⟨1,4⟩,⟨5,5⟩,⟨100,6⟩]

-- Compare with a per-tick scan that never computes an inverse deadline.
def check (f : TimerFormat) (p : PausePlan) (start duration : Nat) :=
  let count := fun t => f.remaining duration (p.elapsed t - p.elapsed start)
  let direct := (List.range' start 32).flatMap fun t =>
    marks.filterMap fun c =>
      if count t ≤ c.threshold && (t == start || c.threshold < count (t-1)) then
        some (Timed.mk t c.event)
      else none
  let xs := f.scheduleCues p.index start duration marks
  let first := Timed.drain xs (start+1)
  let next := Timed.drain first.2 (start+8)
  xs == direct && first.1 ++ next.1 ++ next.2 == xs &&
    next.1 == Timed.between xs (start+1) (start+8)

#guard [fmt,{ fmt with places := 0 },{ fmt with ticksPerSecond := 3, positive := by decide }].all fun f =>
  [PausePlan.prepare [],PausePlan.prepare [⟨1,6,by decide⟩,⟨5,8,by decide⟩]].all fun p =>
    (List.range 10).all fun start => (List.range 16).all (check f p start)

end TimerCueTest
