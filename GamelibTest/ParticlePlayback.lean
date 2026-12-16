import Gamelib.Presentation.ParticlePlayback

namespace GamelibTest.ParticlePlayback
open Gamelib Particle

private def rhythm : Window := ⟨2,5,by decide⟩
private def markers : Timeline Nat Bool :=
  [⟨4,true⟩,⟨2,false⟩,⟨0,true⟩,⟨5,true⟩,⟨2,true⟩,⟨2,true⟩]

private def make (key : Bool) : List (Emitter Nat) :=
  if key then
    [{ id := 2, start := 0, lifetime := 1, burst := 1 },
     { id := 3, start := 4, lifetime := 3, duration := 5, count := 2, period := 3, phase := 7 }]
  else []

#guard (List.range 20).all fun t =>
  let es := trigger make (rhythm.loopEvents markers 0 (t+1))
  loopLoadAt rhythm markers make id t == loadAt es id t &&
    (List.range 22).all fun cut =>
      loopLoadAt rhythm markers make id t cut == loadAt (stopAt es cut) id t

private def far := 10^50
private def afterDelay (_ : Unit) : List (Emitter Nat) :=
  [{ id := 3, start := far, lifetime := 4, burst := 2 }]
private def atTick (t cut : Nat) := loopLoadAt rhythm [⟨2,()⟩] afterDelay id t cut

#guard atTick (far+1) (far+2) == 0
#guard atTick (far+2) (far+2) == 0
#guard atTick (far+2) (far+3) == 6
#guard atTick (far+5) (far+6) == 12
#guard atTick (far+5) (far+5) == 6
#guard atTick (far+6) (far+5) == 0
#guard atTick (4*far+5) (4*far+6) == 12
#guard loopLoadAt rhythm [⟨0,()⟩,⟨5,()⟩] afterDelay id far == 6
#guard loopLoadAt rhythm [⟨0,()⟩,⟨5,()⟩] afterDelay id (far+5) == 0
#guard loopLoadAt rhythm [] afterDelay id far == 0

-- A stream slower than one particle over its whole duration adds no births.
private def slow : Emitter Nat :=
  { id := 1, start := 0, lifetime := 1, burst := 1, duration := far,
    count := 1, period := far+1, valid := by omega }

#guard slow.total == 1 && slow.birthStop == 1
#guard loopLoadAt rhythm [⟨2,()⟩] (fun _ => [slow]) id (3*far+2) == 1
#guard loopLoadAt rhythm [⟨2,()⟩]
  (fun _ => [{ slow with burst := 0, lifetime := far, positive := by decide }]) id far == 0
#guard loopLoadAt rhythm [⟨2,()⟩] (fun _ => [{ slow with period := 1, valid := by decide }])
  (fun _ => 0) far == 0

-- At the sample, the oldest burst has expired and the newest has just fired.
-- Each intervening stream has finished and still contributes all three particles.
private def persistent (_ : Unit) : List (Emitter Nat) :=
  [{ id := 2, start := 0, lifetime := 3*far, positive := by decide,
     burst := 1, duration := 4, count := 1, period := 2 }]

private def now := 2+3*far
#guard loopLoadAt rhythm [⟨2,()⟩] persistent id now == 2 * (3*far)
-- Cutting at the sample also removes the final birth of the previous stream.
#guard loopLoadAt rhythm [⟨2,()⟩] persistent id now now == 2 * (3*far-2)
#guard loopLoadAt rhythm [⟨2,()⟩] persistent id now 2 == 0
#guard loopLoadAt rhythm [⟨2,()⟩] persistent id now 3 == 0
#guard loopLoadAt rhythm [⟨2,()⟩] persistent id now 4 == 2
#guard loopLoadAt rhythm [⟨2,()⟩,⟨2,()⟩] persistent id now == 4 * (3*far)

#guard (List.range 7).all fun k => (List.range 10).all fun a => (List.range 10).all fun b =>
  rhythm.loopCount k a b == (rhythm.loopEvents [⟨k,()⟩] a b).length
#guard rhythm.loopCount 2 2 now == far
#guard rhythm.loopCount 2 2 (now+1) == far+1
#guard rhythm.loopCount 2 now 2 == 0

-- Every tick starts another fractional stream. For ages 3j+1 through 3j+3
-- the cumulative births are 2j+1, 2j+1 and 2j+2.
private def longStream : Emitter Nat :=
  { id := 1, start := 0, lifetime := 3*far, positive := by decide,
    duration := 3*far, count := 2, period := 3, phase := 1 }
private def every : Cycle := ⟨0,1,by decide⟩
private def total := 3*far*far+far

#guard longStream.cycleBirthsBefore every (3*far) == total
#guard longStream.cycleLive every (3*far-1) == total
#guard longStream.cycleLive every (3*far-1) (3*far-1) == total-2*far
#guard longStream.cycleLive every (6*far-1) (3*far) == 0
#guard loopLoadAt ⟨0,1,by decide⟩ [⟨0,()⟩] (fun _ => [longStream]) id (3*far-1) == total

end GamelibTest.ParticlePlayback
