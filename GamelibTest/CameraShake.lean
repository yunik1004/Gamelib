import Gamelib.Space.CameraShake

open Gamelib Gamelib.CameraShake

private def burst := play 0 10 [(0,(99,0)),(3,(3,-4)),(2,(-2,1))]
#guard offset 0 burst 9 == (0,0)
#guard offset 0 burst 10 == (3,-4)
#guard offset 0 burst 13 == (-2,1)
#guard offset 0 burst 15 == (0,0)
#guard firstExcess? 0 burst 5 == none
#guard firstExcess? 0 burst 4 == some 10
#guard project 0 burst true true 10 (1,1) == (4,-3)
#guard project 0 burst false true 10 (1,1) == (1,1)
#guard project 0 burst true false 10 (1,1) == (1,1)
#guard peakTick 1 burst == 0

private def delayed := play 0 0 [(10^12,(-2,0))] ++ play 0 0 [(10^12+1,(3,0))]
#guard firstExcess? 0 delayed 1 == some (10^12)
#guard peakTick 0 delayed == 10^12
#guard Capacity.firstFailure? 0 delayed (fun xs => !xs.isEmpty) == some (10^12+1)
#guard Capacity.firstFailure? 0 burst (fun xs => !xs.isEmpty) == some 0

private def small := (List.range 4).all fun start =>
  (List.range 5).all fun hold =>
    (List.range 6).all fun radius =>
      let plan := play 1 0 [(8,(9,9))] ++ play 0 start [(hold,(2,-1))] ++
        play 0 1 [(2,(-2,1)),(3,(1,-3))]
      firstExcess? 0 plan radius ==
        (List.range 9).find? fun t => radius^2 < squared (offset 0 plan t)
#guard small

open Gamelib.CameraRig

private def view : Shot := ⟨{value := 3/2},(1,0)⟩
private def actor : Target Nat := ⟨1,⟨1,0,1,2⟩,⟨0,0,5,3⟩⟩
private def bar : Rect := ⟨3,0,2,2⟩
private def bottom : Rect := ⟨0,3,6,1⟩
private def moves := play 0 5 [(4,(-1,0)),(3,(1,0)),(1,(-2,1))]
#guard shifted view (0,0) actor.world == ⟨1,0,5/2,3⟩
#guard firstExcess? 0 moves 3 == none
#guard firstIssue? 0 moves view [actor] [bar,bottom] == some 9
#guard firstIssue? 0 moves view [actor] [] == some 12
#guard firstIssue? 1 moves view [actor] [bar,bottom] == none
#guard issues view [actor] [bar,bottom] (offset 0 moves 9) == [.covered actor bar]
#guard issues view [actor] [bar,bottom] (offset 0 moves 12) ==
  [.outside actor,.covered actor bottom]
#guard issues view [actor] [bar,bottom] (-1,0) == []
#guard issues view [actor] [⟨2,1,0,1⟩] (0,0) == []
#guard firstIssue? 0 [] view [actor] [⟨2,0,1,1⟩] == some 0
#guard firstIssue? 0 [] view [{actor with world := ⟨1,0,0,2⟩}] [] == some 0
#guard firstIssue? 0 delayed view [actor] [⟨4,0,1,1⟩] == some (10^12)

private def visibility := (List.range 6).all fun x =>
  (List.range 5).all fun y =>
    let panel : Rect := ⟨x,y,1,1⟩
    firstIssue? 0 moves view [actor] [panel] ==
      (List.range 14).find? fun t =>
        let d := offset 0 moves t
        let l := 2 + 2*d.1
        let r := 5 + 2*d.1
        l < 0 || r > 10 || d.2 != 0 ||
          (l < 2*(x+1 : Int) && 2*(x : Int) < r && d.2 < (y+1 : Int) && (y : Int) < d.2+3)
#guard visibility
