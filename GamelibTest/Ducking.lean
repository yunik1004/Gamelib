import Gamelib.Time.Ducking

namespace GamelibTest.Ducking
open Gamelib

private def speech : Duck.Request Nat :=
  ⟨1,⟨10,16,by decide⟩,{depth := 6,attack := 3,release := 4}⟩
private def warning : Duck.Request Nat := ⟨2,⟨14,18,by decide⟩,{depth := 4}⟩
private def mix := [speech,warning]

#guard speech.interval (-1) == some speech.span
#guard speech.interval 0 == some speech.span
#guard speech.interval 6 == some ⟨13,17,by decide⟩
#guard speech.interval 7 == none
#guard warning.span == warning.trigger

#guard (List.range' 9 12).map (Duck.attenuation mix) ==
  [0,0,2,4,6,6,6,6,9/2,3,3/2,0]
#guard Duck.firstGap mix ⟨12,19,by decide⟩ 4 == some 18
#guard Duck.firstGap mix ⟨12,18,by decide⟩ 4 == none
#guard Duck.firstGap mix ⟨10,13,by decide⟩ 1 == some 10
#guard Duck.firstGap mix ⟨10,20,by decide⟩ 0 == none
#guard Duck.firstGap mix ⟨13,14,by decide⟩ 7 == some 13
#guard Duck.firstGap ([] : List (Duck.Request Nat)) ⟨4,9,by decide⟩ (-1) == none
#guard Duck.firstGap ([] : List (Duck.Request Nat)) ⟨4,9,by decide⟩ 1 == some 4

-- Only ticks strictly above the cap can go uncovered.
#guard Duck.firstUncovered mix (-1) [] 9 20 == none
#guard Duck.firstUncovered mix 3 [] 13 18 == none
#guard Duck.firstUncovered mix 3 [] 13 19 == some 18
#guard Duck.firstUncovered mix 3 [⟨18,19,by decide⟩] 13 19 == none

private def pool : VoicePool Nat := ⟨1,id⟩
private def plays : List (Booking Nat Nat) :=
  [⟨0,1,⟨0,10,by decide⟩⟩,⟨0,2,⟨3,9,by decide⟩⟩,⟨0,0,⟨3,6,by decide⟩⟩,⟨1,3,⟨0,12,by decide⟩⟩]
private def rules (v : VoicePool.Voice Nat) : Option Duck :=
  if v.task == 2 then none else some {depth := 4,attack := 9,release := 2}
private def trace := pool.ducks 0 plays rules
#guard trace.map (fun r => (r.source.task,r.trigger.start,r.trigger.stop)) == [(1,0,3)]
#guard (List.range 7).map (Duck.attenuation trace) == [0,2,4,4,2,0,0]
#guard (({pool with limit := 0}).ducks 0 plays rules).isEmpty

private def fixed := trace.filterMap Duck.Request.fixedAttack
#guard (List.range 6).map (Duck.attenuation fixed) == [0,4/9,8/9,8/9,4/9,0]
#guard (fixed.filterMap Duck.Request.fixedAttack).map (·.rule) == fixed.map (·.rule)
#guard Duck.firstGap fixed ⟨2,6,by decide⟩ 3 == some 2

private def compareFixed (n : Nat) :=
  let last := n%7
  let attack := n/7%8
  let release := n/56%7
  let r : Duck.Request Nat :=
    ⟨0,⟨2,3+last,by omega⟩,{depth := 6,attack,release}⟩
  let rs := [r].filterMap Duck.Request.fixedAttack
  let up (elapsed : Nat) : Rat := if attack ≤ elapsed then 6 else 6 * elapsed / attack
  (List.range 18).all fun t =>
    let expected : Rat :=
      if t < 2 then 0
      else if t < 3+last then up (t-2)
      else if t < 3+last+release then up last * ((3+last+release-t : Nat) : Rat) / release
      else 0
    Duck.attenuation rs t == expected

#guard (List.range 392).all compareFixed

private def compare (n : Nat) :=
  let a : Duck.Request Nat :=
    ⟨0,⟨2,3+n%5,by omega⟩,{depth := 6,attack := n/5%6,release := n/30%6}⟩
  let b : Duck.Request Nat := ⟨1,⟨6,10,by decide⟩,{depth := 3,attack := 1,release := 2}⟩
  let w : Window := ⟨n/180%9,15,by omega⟩
  let threshold := ((n/1620 : Nat) : Rat)/2
  let ticks := List.range' w.start (w.stop-w.start)
  Duck.firstGap [a,b] w threshold ==
    (ticks.find? fun t => Duck.attenuation [a,b] t < threshold) &&
  Duck.firstExcess [b,a] w threshold ==
    (ticks.find? fun t => threshold < Duck.attenuation [a,b] t) &&
  Duck.firstExcessWithValue [b,a] w threshold ==
    (ticks.find? fun t => threshold < Duck.attenuation [a,b] t).map (fun t => (t, Duck.attenuation [a,b] t))

#guard (List.range 22680).all compare

private def long : Duck.Request Nat := ⟨0,⟨0,10^12,by decide⟩,{depth := 6,release := 10^12}⟩
#guard Duck.firstGap [long] ⟨0,2*10^12,by decide⟩ 3 == some (15*10^11+1)

#guard Duck.firstExcess mix ⟨9,19,by decide⟩ 4 == some 13
#guard Duck.firstExcess mix ⟨18,22,by decide⟩ 3 == none
#guard Duck.firstExcess mix ⟨17,22,by decide⟩ 3 == some 17
#guard Duck.firstExcess mix ⟨19,22,by decide⟩ 0 == some 19
#guard Duck.firstExcess mix ⟨20,22,by decide⟩ 0 == none
#guard Duck.firstExcess ([] : List (Duck.Request Nat)) ⟨4,9,by decide⟩ (-1) == some 4
#guard Duck.firstExcessWithValue ([] : List (Duck.Request Nat)) ⟨4,9,by decide⟩ (-1) == some (4,0)
#guard Duck.firstExcess fixed ⟨3,6,by decide⟩ (8/9) == none
#guard Duck.firstExcess [long] ⟨15*10^11,2*10^12,by decide⟩ 3 == none
#guard Duck.firstExcess [long] ⟨15*10^11-1,2*10^12,by decide⟩ 3 == some (15*10^11-1)

end GamelibTest.Ducking
