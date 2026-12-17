import Gamelib.Space.ShakeTransition

open Gamelib Gamelib.CameraRig Gamelib.CameraShake

private def move : Window := ⟨10,12,by decide⟩
private def first : Shot := ⟨{value := 1},(0,0)⟩
private def last : Shot := ⟨{value := 1},(8,0)⟩
private def actor : Target Nat := ⟨1,⟨8,1,1,1⟩,⟨0,0,10,5⟩⟩
private def panel : Rect := ⟨4,2,1,1⟩
private def report (plan : List (Booking Nat Motion.Point)) :=
  crossings 0 plan move first last [actor] [panel]

#guard ((move.partition [12,13,11,9,10,11]).map fun w => (w.start,w.stop)) == [(10,11),(11,12)]
#guard (report []).isEmpty
#guard (report (play 1 10 [(2,(0,1))])).isEmpty
#guard (report (play 0 12 [(2,(0,1))])).isEmpty
#guard (report (play 0 10 [(1,(0,1))])).map Crossing.witness == [87/8]
#guard (report (play 0 11 [(1,(0,1))])).map Crossing.witness == [89/8]
#guard (report (play 0 10 [(2,(0,1))] ++ play 0 11 [(1,(0,-1))])).map
  Crossing.witness == [87/8]

private def includesTime (c : Crossing Nat) (t : Rat) : Bool :=
  c.hold.start ≤ t && t < c.hold.stop && c.enter < t && t < c.leave

private def checkGrid := (List.range 3).all fun start =>
  (List.range 3).all fun duration =>
    let plan := play 0 (10+start) [(duration,(0,1))]
    let hits := report plan
    (List.range 33).all fun i =>
      let time : Rat := 10 + (i : Rat)/16
      let x := 8 - 4*(time-10)
      let active := start*16 ≤ i && i < (start+duration)*16
      hits.any (includesTime · time) == (active && x < 5 && 4 < x+1)
#guard checkGrid

private def zoom : Shot := ⟨{value := 2},(0,0)⟩
#guard (crossings 0 [] move first zoom [actor] [⟨12,1,1,1⟩]).map
  Crossing.witness == [10 + (2/3 + 5/4)/2]
#guard (crossings 0 [] ⟨0,10^12,by decide⟩ first last [actor] [⟨4,1,1,1⟩]).map
  Crossing.witness == [500000000000]

private def rig : CameraRig := ⟨⟨0,0,18,5⟩,(10,5)⟩
private def limits : List (Limit Nat) := [.map rig,.subject actor]
private def shakes := play 0 10 [(1,(2,0)),(1,(-2,0))]
private def spills := breaches 0 shakes move first last limits

#guard checkBounds 0 [] move first last limits
#guard !checkBounds 0 shakes move first last limits
#guard spills.map (fun b => (b.side,b.witness)) ==
  [(.left,41/4),(.right,81/8),(.right,47/4),(.left,47/4)]
#guard gapAt 0 shakes move first last (.subject actor) .right (81/8) == 1/2
#guard gapAt 0 shakes move first last (.subject actor) .right (41/4) == 0
#guard (breaches 0 (play 0 12 [(1,(0,1))]) move first last limits).isEmpty
#guard !checkBounds 0 (play 0 12 [(1,(0,1))]) move first last limits
#guard checkBounds 0 (play 0 9 [(1,(0,1))]) move first last limits
#guard (breaches 0 (play 0 11 [(1,(0,-1))]) move first last limits).map
  (·.side) == [.bottom]
#guard !checkBounds 0 [] move first zoom limits
#guard checkBounds 0 [] ⟨0,10^12,by decide⟩ first last limits

private def inBreach (b : Breach Nat) (t : Rat) :=
  b.hold.start ≤ t && t < b.hold.stop && b.enter < t && t < b.leave

private def edgeGrid := (List.range 7).all fun n =>
  let dx := (n : Int) - 3
  let plan := play 0 11 [(1,(dx,0))]
  let bs := breaches 0 plan move first last limits
  (List.range 33).all fun i =>
    let time : Rat := 10 + (i : Rat)/16
    let x := -(4*(time-10)) + (if i < 16 then 0 else (dx : Rat))
    let outside := x > 0 || x+18 < 10 || x+8 < 0 || x+9 > 10
    bs.any (inBreach · time) == (i > 0 && i < 32 && outside)
#guard edgeGrid

-- Reversed cuts include both endpoints and duplicates at the midpoint.
private def pieces := (Window.mk 0 100000).partition (50000 :: (List.range 100001).reverse)
#guard pieces.length == 100000
#guard pieces.zipIdx.all fun (w,i) => w.start == i && w.stop == i+1
