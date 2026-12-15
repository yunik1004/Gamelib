import Gamelib.Time.GainMix
import Gamelib.Time.VoiceStealing

open Gamelib VoicePool GainMix
namespace GainMixTest

def clips : List (Booking Unit Nat) :=
  [⟨(),0,⟨0,12,by decide⟩⟩,⟨(),1,⟨2,10,by decide⟩⟩,⟨(),2,⟨6,8,by decide⟩⟩]
def curve (v : Voice Nat) : Fade := if v.task == 1 then ⟨4,6⟩ else {}
def vol (v : Voice Nat) : Rat := if v.task == 2 then 0 else 1
def ds := (VoicePool.mk 3 id).durations () clips
def allTicks : Window := ⟨0,12,by decide⟩
#guard peakTick ds curve vol allTicks == 5
#guard peak ds curve vol allTicks == 7/4
#guard peakTick ds curve vol ⟨7,12,by decide⟩ == 7
#guard peakTick ds curve vol ⟨12,20,by decide⟩ == 12
#guard peakTick [] curve vol ⟨2,3,by decide⟩ == 2
#guard peak ds curve (fun _ => -1) allTicks == 0

def long : Window := ⟨0,10^12,by decide⟩
def single : List (Voice Nat × Nat) := [(⟨0,0,long⟩,10^12)]
#guard peakTick single (fun _ => ⟨10^12,10^12⟩) vol long == 5*10^11
#guard peak single (fun _ => ⟨10^12,10^12⟩) vol long == 1/2

def agree (frames : List (Frame Nat)) (rise fall offset : Nat) (level : Rat) : Bool := Id.run do
  let w : Window := ⟨offset,offset+8,by omega⟩
  let fade := fun v : Voice Nat => if v.task == 0 then Fade.mk fall rise else Fade.mk rise fall
  let volume := fun v : Voice Nat => if v.task == 2 then level else 1
  let mix := traceDurations () clips frames
  let p := peakTick mix fade volume w
  let direct := fun t => ((snapshot frames t).map fun v =>
    (fade v).scaledGain v.slot (volume v) t).sum
  let ticks := List.range' offset 8
  return ticks.maxOn? direct == some p && total mix fade volume p == direct p

def check (n : Nat) :=
  let steal : Stealing Nat := ⟨n,fun _ v => some v.task⟩
  [steal.frames (prepare () clips),(VoicePool.mk n id).frames () clips].all fun trace =>
    [0,1,5,15].all fun rise => [0,2,7,14].all fun fall =>
      [0,3,6,10].all fun offset =>
        ([-1,0,1/2,2] : List Rat).all (agree trace rise fall offset)

#guard (List.range 4).all check

#guard fit ds curve vol allTicks (3/2) == some (6/7)
#guard fit ds curve vol allTicks (7/4) == some 1
#guard fit ds curve vol allTicks 0 == some 0
#guard fit [] curve vol allTicks 0 == some 1
#guard fit [] curve vol allTicks (-1) == none
#guard firstExcess ds curve vol allTicks (5/4) == some 4
#guard firstExcess ds curve vol allTicks (7/4) == none
#guard firstExcess ds curve vol ⟨4,5,by decide⟩ 1 == some 4
#guard firstExcess ds curve vol ⟨0,4,by decide⟩ (5/4) == none
#guard firstExcess [] curve vol ⟨20,21,by decide⟩ (-1) == some 20
#guard firstExcess single (fun _ => ⟨10^12,10^12⟩) vol long (1/4) == some (25*10^10+1)

def separated : List (Voice Nat × Nat) :=
  [(⟨0,0,⟨2,3,by decide⟩⟩,1),(⟨1,1,⟨9,11,by decide⟩⟩,2)]
#guard firstExcess separated (fun _ => {}) (fun v => v.task+1) allTicks (1/2) == some 2
#guard peakTick separated (fun _ => {}) (fun v => v.task+1) allTicks == 9

def checkLimit (frames : List (Frame Nat)) (w : Window) (limit : Rat) : Bool :=
  let mix := traceDurations () clips frames
  let ticks := List.range' w.start (w.stop-w.start)
  let levels := fun t => ((snapshot frames t).map fun v =>
    (curve v).scaledGain v.slot (vol v) t).sum
  let exceeds := ticks.find? fun t => limit < levels t
  let factors := 1 :: ticks.filterMap fun t =>
    if levels t > 0 then some (limit / levels t) else none
  firstExcess mix curve vol w limit == exceeds &&
    fit mix curve vol w limit == (if limit < 0 then none else factors.min?)

#guard (List.range 4).all fun n =>
  let steal : Stealing Nat := ⟨n,fun _ v => some v.task⟩
  [steal.frames (prepare () clips),(VoicePool.mk n id).frames () clips].all fun trace =>
    (List.range 14).all fun offset =>
      [1,4,13].all fun span =>
        ([-1,0,1/2,1,5/4,3/2,7/4,2] : List Rat).all
          (checkLimit trace ⟨offset,offset+span+1,by omega⟩)

-- At full volume the loudest tick is 0. With the music reduced, tick 6 binds.
def layered : List (Voice Nat × Nat) :=
  [(⟨0,0,⟨0,4,by decide⟩⟩,4),(⟨1,1,⟨6,10,by decide⟩⟩,4),(⟨2,2,⟨6,9,by decide⟩⟩,3)]
def original (v : Voice Nat) : Rat := if v.task == 0 then 2 else if v.task == 1 then 1 else 1/2
def keep (v : Voice Nat) := v.task == 1
def flat (_ : Voice Nat) : Fade := {}
#guard peakTick layered flat original allTicks == 0
#guard fitSlider layered flat original keep 10 allTicks (6/5) matches .ok 4
#guard peakTick layered flat (sliderVolume original keep 10 4) allTicks == 6
#guard peak layered flat (sliderVolume original keep 10 4) allTicks == 6/5
#guard fitSlider layered flat original keep 10 allTicks (9/10) matches .error 6
#guard fitSlider layered flat original keep 0 allTicks 1 matches .ok 0
#guard fitSlider layered flat original keep (10^12) allTicks (6/5) matches .ok 400000000000
#guard fitSlider layered flat original keep 10 allTicks (119/100) matches .ok 3
#guard fitSlider layered flat original keep 10 allTicks 2 matches .ok 10
#guard fitSlider [] flat original keep 10 allTicks 0 matches .ok 10

def sliderCheck (frames : List (Frame Nat)) (fixed : Voice Nat → Bool)
    (steps : Nat) (limit : Rat) : Bool :=
  let mix := traceDurations () clips frames
  let direct := fun (k t : Nat) => ((snapshot frames t).map fun v =>
    let factor : Rat := if fixed v then 1 else if steps == 0 then 0 else (k : Rat) / steps
    (curve v).scaledGain v.slot (original v) t * factor).sum
  let candidates := List.range (steps+1)
  let safe := candidates.filter fun k => (List.range 12).all fun t => direct k t ≤ limit
  match fitSlider mix curve original fixed steps allTicks limit with
  | .ok k => safe.getLast? == some k
  | .error t => safe.isEmpty && t < 12 && candidates.all fun k => limit < direct k t

#guard (List.range 4).all fun n =>
  let steal : Stealing Nat := ⟨n,fun _ v => some v.task⟩
  [steal.frames (prepare () clips),(VoicePool.mk n id).frames () clips].all fun trace =>
    (List.range 8).all fun mask =>
      [0,1,4,7].all fun steps => ([-1,0,1/2,1,5/4,2,5/2,4] : List Rat).all
        (sliderCheck trace (fun v => mask.testBit v.index) steps)

end GainMixTest
