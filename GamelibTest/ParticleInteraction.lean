import Gamelib.Presentation.ParticleInteraction

namespace GamelibTest.ParticleInteraction
open Gamelib Gamelib.Particle

private def wall (x : Int) : Box3 := ⟨⟨x,-1,-1⟩,⟨x,1,1⟩⟩
private def boxes := [(2,wall 8),(1,wall 4),(3,wall 4)]
private def start : Vector3 := ⟨0,0,0⟩
private def stop : Vector3 := ⟨10,0,0⟩
private def p : Body Nat := ⟨0,{},2⟩
private def q : Body Nat := ⟨1,{origin := stop},2⟩
private def impact (b : Body Nat) (h : Body.Hit Nat) : List (Body Nat) :=
  [⟨h.obstacle,b.motion,1⟩,⟨b.id,{origin := h.position},2⟩]

#guard Body.firstHit? boxes start stop == some ⟨1,2/5,⟨4,0,0⟩⟩
#guard (Body.firstHit? boxes start ⟨3,0,0⟩).isNone
#guard (Body.firstHit? boxes start ⟨4,0,0⟩).map (·.fraction) == some 1
#guard (Body.firstHit? boxes ⟨4,0,0⟩ stop).map (·.fraction) == some 0
#guard
  let fast := {p with motion.velocity := stop, remaining := 1}
  Body.step [fast] 0 boxes impact ==
    [⟨1,{origin := ⟨4,0,0⟩,velocity := stop},1⟩,⟨0,{origin := ⟨4,0,0⟩},2⟩]
#guard Body.step [{p with remaining := 1}] 0 boxes impact == []
#guard (Body.step [p,q,{q with remaining := 0}] (1/5) [] impact).map (·.motion.origin) ==
  [⟨2,0,0⟩,⟨8,0,0⟩]
#guard (Body.step [q,p] (-1/5) [] impact).map (·.motion.origin) ==
  [⟨12,0,0⟩,⟨-2,0,0⟩]

-- Compare every velocity with a direct sum, including coincident and expired rows.
private def compare (strength : Rat) : Bool :=
  let a := {p with motion.origin := ⟨-3/2,1,7⟩,motion.acceleration := ⟨1,-2,0⟩}
  let peers := [a,p,q,a,{q with remaining := 0},p]
  let expected := (peers.filter (·.remaining > 0)).map fun b =>
    (b.id,b.motion.velocityAt 1 + b.pull strength peers)
  (Body.step peers strength [] impact).map (fun b => (b.id,b.motion.velocity)) == expected

#guard [0,1/3,-5/7].all compare

-- A strength of 1/N pulls all stationary particles to the mean in one tick.
#guard
  let peers := List.replicate 50000 p ++ List.replicate 50000 q
  let out := Body.step peers (1/100000) [] impact
  out.length == 100000 && out.all fun b =>
    b.motion.origin == ⟨5,0,0⟩ && b.motion.velocity.x == (if b.id = 0 then 5 else -5)

end GamelibTest.ParticleInteraction
