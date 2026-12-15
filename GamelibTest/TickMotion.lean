import Gamelib.Physics.TickMotion

namespace GamelibTest.TickMotion
open Gamelib.Motion

private def actor : Body := ⟨⟨1,1⟩,(0,0)⟩
private def wall (x speed : Int) : Body × Point := (⟨⟨1,100⟩,(x,0)⟩,(speed,0))
private def corridor (v : Int) := [wall (-4) v,wall 4 v]
private def start := actor.motion (12,1)
private def partialRun := start.run (corridor 0) .elastic 1
private def fullRun := partialRun.resume (corridor 0) .elastic 2

#guard partialRun.status == .limit (1/2)
#guard partialRun.center == (2,1/6)
#guard partialRun.remaining == 5/6
#guard fullRun.status == .complete
#guard fullRun.center == (0,1)
#guard fullRun.remaining == 0
#guard fullRun.impacts == [(1/6,(-12,1)),(1/2,(12,1)),(5/6,(-12,1))]
#guard (start.run (corridor 0) .slide 1).center == (2,1)
#guard (start.run (corridor 0) ⟨1/2,by grind⟩ 2).center == (-3/2,1)
#guard (start.run [] .elastic 0).center == (12,1)
#guard (start.run [wall 14 0] .elastic 0).status == .complete
#guard (start.run [wall 1 0] .elastic 0).status == .penetrating
#guard ((actor.motion (0,0)).run [wall (-4) 4,wall 4 (-4)] .slide 1).status == .conflict
#guard ((actor.motion (0,0)).run [wall (-4) 4,wall 4 (-4)] .slide 1).remaining == 1/2
#guard (start.run [wall 2 0] .elastic 1).center == (-12,1)
#guard ((actor.motion (6,6)).run [wall 5 0,(⟨⟨10,1⟩,(0,5)⟩,(0,0))] .elastic 1).impacts ==
  [(1/2,(-6,-6))]

-- Unfold the moving corridor into a straight path with a reflection every four units.
private def compare : Bool := Id.run do
  for speed in [:41] do
    for direction in [(-1 : Int),1] do
      for shift in [:5] do
        let drift := (shift : Int)-2
        let v := direction*speed + drift
        let m := actor.motion (v,1)
        let count := (speed+1)/4
        let r := m.run (corridor drift) .elastic count
        let sign := if count%2 == 0 then direction else -direction
        let final := drift + sign*((speed : Int) - 4*count)
        if r.status != .complete || r.impacts.length != count then return false
        if r.center != ((final : Rat),1) || r.motion.velocity != (((drift+sign*speed : Int) : Rat),1) then
          return false
  return true

#guard compare

end GamelibTest.TickMotion
