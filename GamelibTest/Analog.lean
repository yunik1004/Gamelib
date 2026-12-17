import Gamelib.Simulation.Dynamics.Pipe
import Gamelib.Interaction.StickTuning
import Gamelib.Interaction.DoubleTap

namespace AnalogTest
open Gamelib Gamelib.Analog Gamelib.Analog.Direction

private def axis : Axis := ⟨10,{dead := 2,full := 12,peak := 20},
  {dead := 3,full := 23,peak := 20}⟩

#guard [-100,-2,0,7,8,9,10,11,12,13,14,15,32,33,100].map axis.read ==
  [-20,-20,-16,-2,0,0,0,0,0,0,1,2,19,20,20]
#guard (Curve.mk 10 11 100 (by decide) (by decide)).level 11 == 100

private def checkCurve (dead width peak raw : Nat) :=
  let c : Curve := ⟨dead,dead+width+1,peak+1,by omega,by omega⟩
  let travel := min (raw-dead) (width+1)
  let n := (List.range (peak+2)).find? fun i => travel*(peak+1) ≤ i*(width+1)
  n == some (c.level raw)

example : ((List.range 5).all fun d => (List.range 8).all fun w =>
    (List.range 9).all fun p => (List.range 20).all (checkCurve d w p)) = true := by native_decide

private def threshold (_ : Direction) : Gate := {release := 2,press := 5}
private def buttons := Analog.system [positive,negative,positive] threshold Direction.level

#guard (buttons.replay [⟨2,some 5⟩,⟨2,none⟩]).isSome
#guard (buttons.replay [⟨2,some 5⟩,⟨1,none⟩]).isNone

private def changes (xs : Timeline Nat (Option Int)) :=
  (buttons.replay xs).map fun out => out.signals.map (fun x => (x.atTime,x.event))

#guard changes [⟨0,some 4⟩,⟨1,some 5⟩,⟨2,some 3⟩,⟨3,some 2⟩] ==
  some [(0,.tick),(1,.key ⟨positive,true⟩),(1,.tick),(2,.tick),
    (3,.key ⟨positive,false⟩),(3,.tick)]
#guard changes [⟨1,some (-6)⟩,⟨1,some 6⟩,⟨2,none⟩] ==
  some [(1,.key ⟨negative,true⟩),(1,.tick),(1,.key ⟨negative,false⟩),
    (1,.key ⟨positive,true⟩),(1,.tick),(2,.cancel)]
#guard changes [⟨5,some 7⟩,⟨4,none⟩] == none

private def hold (_ : Direction) : Hold := {delay := 3,period := some ⟨2,by decide⟩}
#guard (buttons.pipe (Hold.system hold) |>.replay [⟨0,some 6⟩,⟨5,some 4⟩,⟨6,none⟩]).any
  fun out => out.state.2.held.isEmpty && out.signals.map (fun e => (e.atTime,e.event)) ==
    [(3,positive,.hold),(5,positive,.again)]
#guard (buttons.pipe (DoubleTap.system hold (fun _ => some 3)) |>.replay
    [⟨0,some 5⟩,⟨1,some 2⟩,⟨2,some 4⟩,⟨3,some 6⟩,⟨4,some 0⟩]).any
  fun out => out.signals.map (fun e => (e.atTime,e.event)) == [(4,positive,.double)]

private def compare (a b c d : Int) :=
  let xs := [a,b,c,d]
  let expected := xs.foldl (fun (prev : Int) v =>
    if v ≥ 5 then 1 else if v ≤ -5 then -1
    else if v > 2 && prev == 1 then 1 else if v < -2 && prev == -1 then -1 else 0) 0
  (buttons.replay (xs.map fun x => ⟨0,some x⟩)).any fun out =>
    out.state.held == (if expected == 1 then [positive] else if expected == -1 then [negative] else [])

example : (let levels : List Int := [-6,-5,-4,-2,0,2,4,5,6]
    levels.all fun a => levels.all fun b => levels.all fun c => levels.all (compare a b c)) =
    true := by native_decide

open Heading

private def stick : Stick := {center := (10,-10),curve := {dead := 5,full := 15,peak := 10}}
#guard [(10,-10),(13,-6),(15,-9),(16,-2),(20,-10),(19,2),(100,0)].map stick.read ==
  [0,0,1,5,5,10,10]
#guard stick.heading compass (13,-6) == none
#guard stick.heading [] (20,-10) == none
#guard stick.heading [west,north] (20,-10) == none
#guard stick.heading cardinal (16,-4) == some east
#guard stick.heading [north,east] (16,-4) == some north
#guard [(19,-7),(16,-7),(7,-4),(1,-7),(7,-19),(4,-13),(13,-16),(13,-1)].map
  (stick.heading compass) == [some east,some northEast,some northWest,some west,
    some south,some southWest,some southEast,some north]
#guard (Curve.mk 0 10 1000000000 (by decide) (by decide)).radial 25 == 500000000

private def checkRadius (d w p r : Nat) :=
  let c : Curve := ⟨d,d+w+1,p+1,by omega,by omega⟩
  let first := (List.range (p+2)).find? fun n =>
    n == p+1 || r*(p+1)^2 ≤ (d*(p+1)+n*(w+1))^2
  first == some (c.radial r)

example : ((List.range 4).all fun d => (List.range 6).all fun w =>
    (List.range 8).all fun p => (List.range 100).all (checkRadius d w p)) = true := by native_decide

private def menu := Analog.system compass (fun _ => {release := 1,press := 3})
  (stick.level compass)
#guard (menu.replay [⟨0,some (20,-10)⟩,⟨1,some (16,-4)⟩,⟨2,some (13,-6)⟩]).any
  fun out => out.state.held.isEmpty && out.signals.map (·.event) ==
    [.key ⟨east,true⟩,.tick,.key ⟨east,false⟩,.key ⟨northEast,true⟩,.tick,
      .key ⟨northEast,false⟩,.tick]

private def scrollGate (_ : Heading) : Gate := {release := 1,press := 3}
private def scroll := stick.system cardinal scrollGate 19

-- At (9,10) the east score is exactly 81% of the north score.
#guard stick.next cardinal scrollGate 18 (some east) (19,0) == some north
#guard stick.next cardinal scrollGate 19 (some east) (19,0) == some east
#guard stick.next cardinal scrollGate 19 (some east) (28,10) == some east
#guard stick.next cardinal scrollGate 19 (some east) (18,0) == some north
#guard stick.next cardinal scrollGate 0 (some north) (20,0) == some east
#guard stick.next cardinal scrollGate 1 (some north) (20,0) == some north
#guard stick.next cardinal scrollGate 100 (some east) (10,0) == some north
#guard stick.next [north] scrollGate 100 (some east) (19,0) == some north
#guard stick.next cardinal scrollGate 100 (some east) (13,-6) == none
#guard stick.next cardinal scrollGate 100 (some east) (13,-5) == none
#guard stick.next cardinal (fun k => if k == east then {release := 9,press := 10}
    else scrollGate k) 100 (some east) (19,0) == some north

#guard (scroll.replay [⟨0,some (20,-10)⟩,⟨1,some (19,0)⟩,⟨2,none⟩,⟨3,some (19,0)⟩]).any
  fun out => out.signals.map (·.event) ==
    [.key ⟨east,true⟩,.tick,.tick,.cancel,.key ⟨north,true⟩,.tick]
#guard (scroll.replay [⟨4,some (20,-10)⟩,⟨3,none⟩]).isNone

private def scrollHold (_ : Heading) : Hold := {delay := 2,period := some ⟨1,by decide⟩}
#guard ((scroll.pipe (Hold.system scrollHold)).replay
    [⟨0,some (20,-10)⟩,⟨1,some (19,0)⟩,⟨2,some (20,-1)⟩,⟨3,some (19,0)⟩,
     ⟨4,some (18,0)⟩,⟨6,some (18,0)⟩]).any fun out =>
    out.signals.map (fun e => (e.atTime,e.event)) ==
      [(2,east,.hold),(3,east,.again),(4,east,.again),(6,north,.hold)]

private def path : List (Stick.Observation Nat) :=
  [⟨0,(20,-10),some east⟩,⟨1,(19,0),some east⟩,⟨2,(18,0),some north⟩,⟨3,(10,-10),none⟩]
private def rows := stick.limits cardinal scrollGate none path

#guard (Stick.tune rows).any fun r => r.first == 19 && r.stop == some 36
#guard Stick.closest rows 0 == some 19
#guard Stick.closest rows 22 == some 22
#guard Stick.closest rows 100 == some 35
#guard Stick.closest (Id := Nat) [] 100 == some 100
#guard (Band.conflict rows).isNone
#guard stick.trace cardinal scrollGate 19 none path == [none,some east,some east,some north,none]

private def switchEarly := stick.limits cardinal scrollGate (some east)
  [⟨4,(19,0),some north⟩]
#guard Stick.closest (rows ++ switchEarly) 22 == none
#guard (Band.conflict (rows ++ switchEarly)).any fun (a,b) => a.output == 1 && b.output == 4
private def impossible := stick.limits cardinal scrollGate none [⟨5,(13,-6),some east⟩]
#guard (Stick.tune impossible).isNone
#guard (Band.conflict impossible).any fun (a,b) => a.output == 5 && b.output == 5

-- Derive the expected direction from the squared radius and the
-- difference of axis squares, with a different gate on each button.
private def grid (x y : Nat) (m : Fin 101) : Bool :=
  let device : Stick := {curve := {dead := 2,full := 12,peak := 10}}
  let gate : Heading → Gate := fun k =>
    if k == east then {release := 2,press := 6} else {release := 1,press := 3}
  let expected :=
    if 16 < x*x+y*y && 0 < x && (y ≤ x || 100*(y*y-x*x) ≤ m.val*y*y) then some east
    else if x < y && 16 < x*x+y*y then some north
    else none
  let o : Stick.Observation Unit := ⟨(),(x,y),expected⟩
  device.next cardinal gate m (some east) o.raw == expected &&
    (device.limit cardinal gate (some east) o).accepts m.val

example : ((List.range 32).all fun x => (List.range 32).all fun y =>
    (List.finRange 101).all (grid x y)) = true := by native_decide

end AnalogTest
