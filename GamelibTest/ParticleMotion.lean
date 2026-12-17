import Gamelib.Presentation.ParticleMotion

namespace GamelibTest.ParticleMotion
open Gamelib Gamelib.Particle

private def sparks : Emitter String :=
  {id := "arc", start := 10, lifetime := 6, burst := 2, duration := 6, count := 1, period := 2}
private def fall : Motion := ⟨⟨1,2,3⟩,⟨1/2,3,0⟩,⟨0,-2,0⟩⟩
private def curve : Animation.Clip Appearance :=
  { first := ⟨1,⟨2,0,0⟩,1⟩
    rest := [⟨2,⟨5,⟨0,0,1⟩,1/2⟩⟩,⟨4,⟨-1,⟨0,1,0⟩,-1⟩⟩]
    duration := 6
    positive := by decide
    ordered := by simp
    inside := by simp }
private def sample := sparks.sample? fall curve.index

#guard fall.position (1/2) == ⟨5/4,13/4,3⟩
#guard sample 10 0 10 == some ⟨fall.origin,fall.velocity,curve.first⟩
#guard sample 10 1 11 == some ⟨⟨3/2,4,3⟩,⟨1/2,1,0⟩,⟨3,⟨1,0,1/2⟩,3/4⟩⟩
#guard (sample 10 0 12).map (·.appearance) == some ⟨5,⟨0,0,1⟩,1/2⟩
#guard (sample 10 0 13).map (·.appearance) == some ⟨2,⟨0,1/2,1/2⟩,0⟩
#guard (sample 10 0 15).map (·.appearance) == some ⟨0,⟨0,1,0⟩,0⟩
#guard (sample 10 0 16).isNone && (sample 10 0 9).isNone
#guard (sample 10 2 10).isNone && (sample 12 0 12).isNone
#guard sample 11 0 12 == sample 10 0 11
#guard ({sparks with lifetime := 5, positive := by decide}.sample? fall curve.index 10 0 10).isNone
#guard ((sparks.stopAt 11).sample? fall curve.index 11 0 11).isNone
#guard (sparks.stopAt 11).sample? fall curve.index 10 0 14 == sample 10 0 14
#guard ({opacity := 2} : Appearance).clamp.opacity == 1

-- Count active samples independently for each tick across cuts and expirations.
#guard (List.range 19).all fun cut =>
  let e := sparks.stopAt cut
  (List.range 23).all fun t =>
    let count := (List.range 17).map fun b =>
      (List.range 3).countP fun i => (e.sample? fall curve.index b i t).isSome
    count.sum == e.live t

end GamelibTest.ParticleMotion
