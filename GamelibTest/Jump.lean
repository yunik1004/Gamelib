import Gamelib.Physics.Jump

namespace GamelibTest.Jump
open Gamelib Gamelib.Motion

private def arc : Jump := ⟨6,2⟩
#guard arc.apex 7 == 3
#guard arc.apex 2 == 2
#guard arc.clears 3 16 7
#guard !arc.clears 3 15 7
#guard arc.crossing? 12 8 == none
#guard arc.crossing? 10 4 == none
#guard arc.crossing? 10 5 == some 5
#guard arc.crossing? 8 7 == some 6
#guard arc.crossing? 0 7 == some 7
#guard arc.crossing? (-1) 7 == none
#guard arc.crossing? (-1) 8 == some 8
#guard (Jump.mk (-2) 0).crossing? (-1) 0 == none
#guard (Jump.mk (-2) 0).crossing? (-1) 1 == some 1
#guard (Jump.mk 1 0).crossing? 0 100 == none
#guard (Jump.mk 1000000000 1).crossing? 0 3000000000 == some 2000000001

private def bounds (span : Interval Int) :=
  (arc.speeds? 0 span 7).map fun i => (i.first,i.last)

#guard bounds ⟨14,22,by decide⟩ == some (2,3)
#guard bounds ⟨-22,-14,by decide⟩ == some (-3,-2)
#guard bounds ⟨-6,6,by decide⟩ == some (0,0)
#guard bounds ⟨15,20,by decide⟩ == none

private def compareSteps : Bool := Id.run do
  for v in [0:11] do
    for g in [0:5] do
      let j : Jump := ⟨(v : Int)-3,g⟩
      for level in [0:17] do
        let y := (level : Int)-6
        let mut h : Int := 0
        let mut dy := j.launch
        let mut best := 0
        let mut top : Int := 0
        let mut hit : Option Nat := none
        for t in [0:16] do
          if j.height t != h || j.apex t != best || j.crossing? y t != hit then return false
          if h > y && h + dy ≤ y then hit := some (t+1)
          h := h + dy
          dy := dy - g
          if h > top then
            top := h
            best := t+1
  return true

#guard compareSteps

end GamelibTest.Jump
