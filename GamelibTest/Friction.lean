import Gamelib.Physics.TickMotion

namespace GamelibTest.Friction
open Gamelib.Motion

private def actor : Body := ⟨⟨1,1⟩,(0,0)⟩
private def floorTile (speed : Int) : Body × Point := (⟨⟨30,1⟩,(0,-4)⟩,(speed,0))
private def wall (x : Int) : Body × Point := (⟨⟨1,30⟩,(x,0)⟩,(0,0))
private def half : Friction := ⟨1/2,by grind⟩
private def fall := actor.motion (6,-4)

#guard (Friction.of? (-1)).isNone
#guard (Friction.of? 2).isSome
#guard fall.respondWith [floorTile 3] .slide .zero == .resolved (1/2) (6,0)
#guard fall.respondWith [floorTile 3] .slide half == .resolved (1/2) (4,0)
#guard fall.respondWith [floorTile 3] .elastic half == .resolved (1/2) (3,4)
#guard fall.respondWith [floorTile 9] .slide half == .resolved (1/2) (8,0)
#guard fall.respondWith [floorTile 9,floorTile 3] .slide half == .resolved (1/2) (6,0)
#guard fall.respondWith [floorTile 3,floorTile 3] .slide half == .resolved (1/2) (4,0)
#guard fall.respondWith [floorTile 3,wall 5] .elastic half == .resolved (1/2) (-6,4)
#guard (actor.motion (0,-4)).respondWith [floorTile 5,wall 2] .slide half == .resolved (1/2) (0,0)
#guard (actor.motion (0,-4)).respondWith [floorTile 5,wall (-2)] .slide half == .resolved (1/2) (2,0)
#guard (actor.motion (-6,-4)).respondWith [wall (-5)] .slide half == .resolved (1/2) (0,-1)

private def scene := [floorTile 0,wall 6]
private def first := fall.run scene .slide 1 half
private def rest := first.resume scene .slide 1 half
#guard first.status == .limit (3/4)
#guard rest.impacts == [(1/2,(4,0)),(3/4,(0,0))]
#guard rest.center == (4,-2)
#guard rest.status == .complete

-- Compare the relative slip left after the impulse against the scalar formula.
private def compare : Bool := Id.run do
  for i in [:15] do
    for j in [:11] do
      for k in [3:10] do
        let x := (i : Int)-7
        let belt := (j : Int)-5
        let dy := (k : Int)
        let slip : Rat := ((x-belt : Int) : Rat)
        let cap : Rat := (dy : Rat)/2
        let remaining := if slip < 0 then min 0 (slip+cap) else max 0 (slip-cap)
        let expected := Response.resolved (2/(dy : Rat)) ((belt : Rat)+remaining,0)
        if (actor.motion (x,-dy)).respondWith [floorTile belt] .slide half != expected then
          return false
  return true

#guard compare

end GamelibTest.Friction
