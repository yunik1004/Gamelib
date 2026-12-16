import Gamelib.Presentation.ParticleBounds

namespace GamelibTest.ParticleBounds
open Gamelib Particle

private def check (life duration count phase period : Nat) :=
  let e : Emitter Nat := { id := 1, start := 2, lifetime := life+1, positive := by omega,
                           duration, count, period := 3, phase, burst := phase%2, valid := by decide }
  let c : Cycle := ⟨1,period+1,by omega⟩
  let copies := (List.range (c.before 23)).map fun i => e.shift (c.due i)
  (List.range 23).all fun t =>
    e.live t ≤ e.liveBound && loadAt copies id t ≤ e.cycleLiveBound c

#guard (List.range 5).all fun life => [0,1,4,11].all fun duration =>
  [0,1,2,3,7].all fun count => [0,1,5].all fun phase =>
    [0,1,4,9].all (check life duration count phase)

private def steady : Emitter Unit :=
  { id := (), start := 0, lifetime := 4, duration := 120, count := 2, period := 3 }
#guard steady.liveBound == 3
#guard steady.live 4 == 3
#guard steady.cycleLiveBound ⟨0,1,by decide⟩ == 320
#guard steady.cycleLive ⟨0,1,by decide⟩ 122 == 320
#guard steady.cycleLiveBound ⟨0,123,by decide⟩ == 3
#guard ({ steady with burst := 10 }).liveBound == 12
#guard ({ steady with duration := 1 }).liveBound == 0

end GamelibTest.ParticleBounds
