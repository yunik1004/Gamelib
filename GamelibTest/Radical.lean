import Gamelib.Core.Radical

open Gamelib.Radical
#guard sqrtRat? 24 == none
#guard sqrtRat? (4/9) == some (2/3)
#guard sqrtBounds? 24 1000 == some (2449/500,4899/1000)
#guard sqrtBounds? (4/9) 1 == some (2/3,2/3)
#guard sqrtBounds? 0 1 == some (0,0)
#guard sqrtBounds? (-1) 1 == none
#guard sqrtBounds? 1 0 == none
#guard (List.range 80).all fun n => (List.range 12).all fun d =>
  [1,10,1000].all fun k =>
    let x := (n : Rat) / (d+1 : Nat)
    (sqrtBounds? x k).any fun (a,b) =>
      0 ≤ a && a*a ≤ x && x ≤ b*b && a ≤ b && (b-a)*k ≤ 1
