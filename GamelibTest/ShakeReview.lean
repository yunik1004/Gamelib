import Gamelib.Space.ShakeReview.Settings

open Gamelib Gamelib.CameraRig Gamelib.CameraShake

private def rig : CameraRig := ⟨⟨0,0,18,9⟩,(10,5)⟩
private def actor : Target Nat := ⟨1,⟨8,3,1,1⟩,rig.screen⟩
private def start : Shot := ⟨{value := 1},(0,2)⟩
private def finish : Shot := ⟨{value := 1},(8,2)⟩
private def move : Window := ⟨10,12,by decide⟩
private def test (plan : List (Booking Nat Motion.Point)) (y : Nat) :=
  review 0 plan move start finish rig [actor] [⟨4,y,1,1⟩] {pan := some 8, zoomChange := some 0}

private def shift := play 0 10 [(2,(0,1))]
#guard (test [] 2).passed
#guard (test shift 3).passed
#guard !(test shift 2).passed
#guard (test shift 2).baseObstructions.isEmpty
#guard (test shift 2).crossings.map Crossing.witness == [11]
#guard !(test shift 1).passed
#guard (test shift 1).baseObstructions.length == 1
#guard (test shift 1).crossings.isEmpty
#guard (test shift 1).breaches.isEmpty

private def late := test (play 0 12 [(1,(0,3))]) 3
#guard !late.passed
#guard late.breaches.isEmpty && late.finish.issues.isEmpty
#guard late.finish.excesses == [⟨.map rig,.top,1⟩]
#guard (test (play 0 10 [(1,(2,0))]) 3).start.excesses ==
  [⟨.map rig,.left,2⟩,⟨.subject actor,.right,1⟩]

private def finalPanel := review 0 (play 0 12 [(1,(0,1))]) move start finish rig
  [actor] [⟨0,2,1,1⟩] {}
#guard !finalPanel.passed
#guard finalPanel.finish.issues == [.covered actor ⟨0,2,1,1⟩]
#guard finalPanel.crossings.isEmpty && finalPanel.finish.excesses.isEmpty

#guard !(review 0 [] move start finish rig [actor] [] {pan := some (15/2)}).panOK
#guard !(review 0 [] move start ⟨{value := 2},(8,2)⟩ rig [actor] []
  {zoomChange := some (1/2)}).zoomOK
#guard !(review 0 [] move start finish rig [actor] [rig.screen] {}).start.baseValid

private def compare := (List.range 6).all fun y =>
  (List.range 5).all fun k =>
    let plan := play 0 10 [(k,(0,1))]
    let panels : List Rect := [⟨4,y,1,1⟩]
    let bounds := [Limit.map rig,.subject actor]
    (test plan y).passed ==
      (rig.checkLeg [actor] panels {pan := some 8, zoomChange := some 0} start finish &&
       (issues start [actor] panels (offset 0 plan 10)).isEmpty &&
       (issues finish [actor] panels (offset 0 plan 12)).isEmpty &&
       (crossings 0 plan move start finish [actor] panels).isEmpty &&
       checkBounds 0 plan move start finish bounds)
#guard compare

private def muted := withSettings shift true [⟨10,false⟩,⟨11,true⟩]
#guard offset 0 muted 10 == (0,0)
#guard offset 0 muted 11 == (0,1)
#guard offset 0 muted 12 == (0,0)
#guard (test muted 2).crossings.map Crossing.witness == [89/8]
#guard (test (withSettings shift true [⟨10,false⟩,⟨12,true⟩]) 2).passed

private def resumed := withSettings (play 0 4 [(2,(0,2)),(4,(1,0))]) true
  [⟨8,true⟩,⟨5,false⟩]
#guard offset 0 resumed 5 == (0,0)
#guard offset 0 resumed 8 == (1,0)
#guard offset 0 resumed 10 == (0,0)

private def accepts (plan : List (Booking Nat Motion.Point)) (y : Nat) :=
  checkMove 0 plan move start finish rig [actor] [⟨4,y,1,1⟩] {pan := some 8, zoomChange := some 0}

#guard accepts shift 3
#guard !accepts shift 1
#guard !accepts shift 2
#guard !accepts (play 0 12 [(1,(0,3))]) 3
#guard !checkMove 0 [] move start finish rig [actor] [] {pan := some (15/2)}

private def allSettings (plan : List (Booking Nat Motion.Point)) (y : Nat) :=
  checkAllSettings 0 plan move start finish rig [actor] [⟨4,y,1,1⟩]
    {pan := some 8, zoomChange := some 0}

#guard allSettings shift 3
-- The shifted track clears the panel but the base leg crosses it.
#guard (test shift 1).crossings.isEmpty && !accepts [] 1 && !allSettings shift 1
#guard accepts [] 2 && !accepts shift 2 && !allSettings shift 2
-- A change at the final tick still affects the endpoint.
#guard !allSettings (play 0 12 [(1,(0,3))]) 3
#guard allSettings (play 0 13 [(1,(0,3))]) 3

-- The two-tick move has three sampled ticks including the final endpoint.
#guard (List.range 6).all fun y => (List.range 4).all fun duration =>
  let plan := play 0 10 [(duration,(0,1))]
  allSettings plan y == ((List.range 8).all fun mask =>
    let changes := [Timed.mk 11 (mask.testBit 1), Timed.mk 12 (mask.testBit 2)]
    (test (withSettings plan (mask.testBit 0) changes) y).passed)

-- Later bookings come first. Include cancellation, another camera and a new
-- displacement at the final tick.
private def compareMove (n : Nat) :=
  let y := n % 6
  let tick := 9 + n / 6 % 5
  let dy := (n / 30 % 5 : Int) - 2
  let plan := play 0 tick [(1,(0,dy))] ++ play 1 10 [(2,(10,0))] ++ shift
  accepts plan y == (test plan y).passed

#guard (List.range 150).all compareMove

-- A long stationary shot with one signed displacement per tick.
private def longPlan := play 0 0 (List.replicate 5000 (1,(0,1)))
#guard checkMove 0 longPlan (Window.mk 0 5000) start start rig [actor] [] {}
