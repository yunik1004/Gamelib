import Gamelib.Presentation.ParticlePeak

namespace GamelibTest.ParticlePeak
open Gamelib Particle

private def loop : Window := ⟨2,5,by decide⟩
private def cues : Timeline Nat Bool := [⟨1,true⟩,⟨2,false⟩,⟨5,true⟩]
private def effects (opening : Bool) : List (Emitter Nat) :=
  if opening then [{ id := 2, start := 0, lifetime := 3, burst := 4 }]
  else [{ id := 1, start := 0, lifetime := 4, burst := 2 }]

#guard (loopPeak loop cues effects id).2 == 10
#guard (loopPeak loop [⟨2,false⟩] effects id).2 == 4
#guard loopPeak loop [] effects id == (0,0)
#guard loopPeak loop [⟨5,true⟩] effects id == (0,0)
#guard loopPeak loop cues effects (fun _ => 0) == (0,0)

private def check (delay duration life phase : Nat) :=
  let make := fun opening =>
    (effects opening).map fun e =>
      { e with
        start := delay, duration, lifetime := life+1, positive := by omega
        count := 2, period := 3, phase, valid := by decide }
  let ms := cues ++ [⟨3,false⟩,⟨3,false⟩]
  let peak := loopPeak loop ms make id
  let replay := trigger make (loop.loopEvents ms 0 24)
  let loads := (List.range 24).map (loadAt replay id)
  peak.2 == (0 :: loads).max (by simp) && peak.2 == loadAt replay id peak.1

#guard (List.range 3).all fun delay => (List.range 5).all fun duration =>
  (List.range 6).all fun life => [0,1,5].all (check delay duration life)

private def far := 10^50
private def stream (_ : Unit) : List (Emitter Nat) :=
  [{ id := 1, start := far, lifetime := 3*far, positive := by decide,
     duration := 3*far, count := 2, period := 3, phase := 1 }]
#guard (loopPeak ⟨0,1,by decide⟩ [⟨0,()⟩] stream id).2 == 6*far*far

-- The intro overlaps the repeating emitter after a long delay.
private def delayed (introCue : Bool) : List (Emitter Nat) :=
  if introCue then [{ id := 1, start := far, lifetime := far, positive := by decide, burst := 5 }]
  else [{ id := 1, start := far+2, lifetime := 4, burst := 2 }]

#guard (loopPeak loop cues delayed id).2 == 9

private def wide : Window := ⟨1,far+1,by decide⟩
private def sparse : Timeline Nat Bool := [⟨0,true⟩,⟨1,false⟩]
private def rare (opening : Bool) : List (Emitter Nat) :=
  if opening then [{ id := 2, start := far, lifetime := 2, burst := 4 }]
  else [{ id := 1, start := 0, lifetime := 2, duration := far,
          count := 1, period := far, valid := by decide }]

-- One fractional birth coincides with the delayed intro at the end of the first loop.
#guard loopPeak wide sparse rare id == (far,9)
#guard loopPeakIn wide sparse rare id ⟨0,far,by decide⟩ == (0,0)
#guard loopPeakIn wide sparse rare id ⟨0,far+1,by decide⟩ == (far,9)
#guard loopPeakIn wide sparse rare id ⟨far+1,2*far+2,by decide⟩ == (far+1,9)
#guard loopPeakIn wide sparse rare id ⟨far+2,4*far,by decide⟩ == (2*far,1)
#guard loopWindowLoad wide sparse rare id far (3*far+1) == 11
#guard loopWindowLoad wide sparse rare id (far+1) far == 0
#guard loopWindowLoad wide sparse rare id far far == 0

private def windowCheck (start len : Nat) :=
  let span : Window := ⟨start,start+len+1,by omega⟩
  let es := trigger effects (loop.loopEvents cues 0 span.stop)
  let ticks := List.range' start (len+1)
  let loads := ticks.map (loadAt es id)
  let top := (0 :: loads).max (by simp)
  let count := (es.map fun e =>
    id e.id * (e.birthsBefore span.stop - e.birthsBefore (start+1-e.lifetime))).sum
  loopPeakIn loop cues effects id span == (start+loads.idxOf top,top) &&
    loopWindowLoad loop cues effects id start span.stop == count &&
    (List.range 11).all fun limit =>
      firstLoopOverloadIn loop cues effects id span limit ==
        ticks.find? (fun t => limit < loadAt es id t)

#guard (List.range 12).all fun start => (List.range 24).all (windowCheck start)

-- A long query after the intro only needs one settled period.
#guard loopPeakIn loop cues effects id ⟨5,far,by decide⟩ == (5,4)
#guard loopPeakIn loop cues effects id ⟨6,far,by decide⟩ == (8,4)
#guard loopPeakIn loop cues effects id ⟨0,far,by decide⟩ == (2,10)

-- A dense stream fills its pool before the first copy expires.
private def denseLoop : Window := ⟨0,2*far+1,by decide⟩
private def oneCue : Timeline Nat Unit := [⟨0,()⟩]
private def dense (_ : Unit) : List (Emitter Nat) :=
  [{ id := 1, start := 0, duration := far, count := 2, period := 3, lifetime := 4 }]
private def ramp (_ : Unit) : List (Emitter Nat) :=
  [{ id := 1, start := 0, duration := far, count := 1, lifetime := far, positive := by decide }]

#guard loopPeakBound denseLoop oneCue dense id 0 far == 3
#guard loopPeakBound denseLoop oneCue dense id 0 3 == 2
#guard loopPeakBound denseLoop oneCue dense id far 0 == 0
#guard loopPeakIn denseLoop oneCue dense id ⟨0,far,by decide⟩ == (4,3)
#guard (loopPeak denseLoop oneCue dense id).2 == 3
#guard loopPeakIn denseLoop oneCue ramp id ⟨0,far,by decide⟩ == (far-1,far)
#guard (loopPeak denseLoop oneCue ramp id).2 == far
#guard loopPeakIn ⟨0,1,by decide⟩ oneCue stream id ⟨0,10*far,by decide⟩ ==
  (7*far-2,6*far*far)

end GamelibTest.ParticlePeak
