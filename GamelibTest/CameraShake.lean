import Gamelib.Space.CameraShake

open Gamelib Gamelib.CameraShake

private def delayed := play 0 0 [(10^12,(-2,0))] ++ play 0 0 [(10^12+1,(3,0))]

open Gamelib.CameraRig

private def view : Shot := ⟨{value := 3/2},(1,0)⟩
private def actor : Target Nat := ⟨1,⟨1,0,1,2⟩,⟨0,0,5,3⟩⟩
private def bar : Rect := ⟨3,0,2,2⟩
private def bottom : Rect := ⟨0,3,6,1⟩
private def moves := play 0 5 [(4,(-1,0)),(3,(1,0)),(1,(-2,1))]
#guard shifted view (0,0) actor.world == ⟨1,0,5/2,3⟩
#guard firstExcess? 0 moves 3 == none
example (deadline : Nat) :
    (firstIssue? 0 moves view [actor] [bar,bottom]).any (· ≤ deadline) ↔
      ∃ t ≤ deadline, ¬Clear view [actor] [bar,bottom] (offset 0 moves t) :=
  (firstIssue_first 0 moves view [actor] [bar,bottom]).by_deadline deadline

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

-- At tick zero, disabling the leftward shift exposes a covered subject.
private def masking := play 0 0 [(2,(-1,0))]
private def obstruction : Rect := ⟨2,0,1,1⟩
#guard firstIssue? 0 masking view [actor] [obstruction] == some 2
#guard firstSettingIssue? 0 masking view [actor] [obstruction] == some 0
#guard firstSettingIssue? 0 masking view [actor] [bar] == none
#guard firstSettingIssue? 1 moves view [actor] [bar,bottom] == none
#guard !(firstSettingIssue? 0 moves view [actor] [bar,bottom]).any (· ≤ 8)
#guard (firstSettingIssue? 0 moves view [actor] [bar,bottom]).any (· ≤ 9)
#guard firstSettingIssue? 0 delayed view [actor] [⟨4,0,1,1⟩] == some (10^12)

example (deadline : Nat) :
    (firstSettingIssue? 0 moves view [actor] [bar,bottom]).any (· ≤ deadline) ↔
      ∃ t ≤ deadline, ∃ (initial : Bool) (changes : Timeline Nat Bool),
        ¬Clear view [actor] [bar,bottom] (offset 0 (withSettings moves initial changes) t) :=
  (firstSettingIssue_first 0 moves view [actor] [bar,bottom]).by_deadline deadline

-- Enumerate every enable pattern while the three-tick track runs. After
-- tick two the subject stays at its unshifted position. Double coordinates
-- to compare panel edges against the subject's half-pixel right edge.
#guard (List.range 6).all fun x => (List.range 5).all fun y =>
  let track := play 0 0 [(1,(-1,0)),(1,(1,0)),(1,(2,0))]
  let expected := (List.range 4).find? fun t =>
    (List.range 8).any fun mask =>
      let dx : Int := if mask.testBit t then [-1,1,2][t]?.getD 0 else 0
      2 + 2*dx < 2*(x+1 : Int) && 2*(x : Int) < 5 + 2*dx && y < 3
  firstSettingIssue? 0 track view [actor] [⟨x,y,1,1⟩] == expected

example (initial : Bool) (changes : Timeline Nat Bool) (t : Nat) :
    Clear view [actor] [bar] (offset 0 (withSettings masking initial changes) t) :=
  (firstSettingIssue_none_iff 0 masking view [actor] [bar]).mp (by decide +kernel)
    initial changes t
