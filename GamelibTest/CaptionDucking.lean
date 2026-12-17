import Gamelib.Presentation.CaptionDucking
import Gamelib.Time.VoiceStealing.Playback

open Gamelib VoicePool
namespace CaptionDuckingTest

def clips : List (Booking Bool String) :=
  [⟨false,"line",⟨0,12,by decide⟩⟩,⟨true,"bell",⟨3,9,by decide⟩⟩,
   ⟨true,"alert",⟨5,8,by decide⟩⟩,⟨true,"bell",⟨6,10,by decide⟩⟩]

def effects : Stealing String :=
  ⟨1,fun _ old => if old.task == "alert" then none else some 0⟩
def triggers := effects.frames (prepare true clips)
def reductions := traceDucks true clips
  (fun v => if v.task == "bell" then some {depth := 6,release := 2} else none) triggers
def speech := effects.frames (prepare false clips)
def audit (rows : List (Caption Unit)) (cap : Rat) :=
  Caption.duckGaps rows false clips speech (fun _ => {}) (fun _ => 1)
    (fun _ => reductions) (fun _ => cap) (fun _ => true)

#guard reductions.map (fun r => (r.source.index,r.trigger.start,r.trigger.stop)) == [(1,3,5)]
#guard [2,3,4,5,6,7].map (Duck.attenuation reductions) == [0,6,6,6,3,0]
def early : Caption Unit := ⟨0,(),⟨0,3,by decide⟩⟩
#guard audit [early] 3 == [(0,6)]
#guard audit [early] 2 == [(0,7)]
#guard audit [early] 6 == [(0,3)]
#guard audit [early,⟨0,(),⟨6,12,by decide⟩⟩] 3 == []
#guard audit [early,⟨1,(),⟨6,12,by decide⟩⟩] 3 == [(0,6)]
#guard audit [] (-1) == []

def check (attack release : Nat) (cap level : Rat) (stop : Nat) : Bool :=
  let extra : Duck.Request (Voice String) :=
    ⟨⟨8,"cue",⟨6,9,by decide⟩⟩,⟨6,9,by decide⟩,{depth := 5,attack,release}⟩
  let rs := extra :: reductions
  let fade : Fade := ⟨3,2⟩
  let w : Window := ⟨0,12,by decide⟩
  let rows : List (Caption Unit) := [⟨0,(),⟨0,stop+1,by omega⟩⟩]
  let expected := (List.range 12).find? fun t =>
    t > stop && level ≤ fade.gain w t && Duck.attenuation rs t ≤ cap
  Caption.duckGaps rows false clips speech (fun _ => fade) (fun _ => level)
    (fun _ => rs) (fun _ => cap) (fun _ => true) == expected.toList.map (0,·)

#guard [0,1,3].all fun a => [0,1,4].all fun r =>
  ([-1,0,2,3,5,6] : List Rat).all fun cap =>
    ([0,1/2,1,2] : List Rat).all fun level => (List.range 12).all (check a r cap level)

def long : Duck.Request Unit := ⟨(),⟨2,10^12,by decide⟩,{depth := 8}⟩
#guard Duck.firstUncovered [long] 2 [⟨0,2,by decide⟩] 0 (10^12+1) == some (10^12)

end CaptionDuckingTest
