import Gamelib.Core.Quadratic

namespace GamelibTest.Quadratic
open Gamelib

#guard (Quadratic.mk 0 0 0).firstNonpositive 0 == some (0,0)
#guard (Quadratic.mk 0 0 1).firstNonpositive 100 == none
#guard (Quadratic.mk 0 (-2) 5).firstNonpositive 3 == some (3,3)
#guard (Quadratic.mk (-1) 4 0).minimumTime 4 == 0
#guard (Quadratic.mk 8 (-6) 1).firstNonpositive 1 == some (1,3/8)
#guard (Quadratic.mk 9 (-30) 25).firstNonpositive 1 == none
#guard (Quadratic.mk 9 (-30) 25).firstNonpositive 2 == some (2,5/3)
#guard (Quadratic.mk 1 0 (-1)).firstNonpositive 0 == some (0,0)

-- Integer coefficients with |a| at most two put every interior minimum
-- on the quarter-tick grid. Scan it directly, taking the first tie.
private def check (q : Quadratic) (cap : Nat) : Bool := Id.run do
  let times := (List.range (4*cap+1)).map fun (i : Nat) => (i : Rat)/4
  let best := times.foldl (fun u t => if q.value t < q.value u then t else u) 0
  if q.minimumTime cap != best then return false
  let hit := times.find? fun t => q.value t ≤ 0
  match q.firstNonpositive cap, hit with
  | none, none => return true
  | some (n,t), some first =>
    return n == first.ceil.toNat && 0 ≤ t && t ≤ n && q.value t ≤ 0
  | _, _ => return false

example : ([-2,-1,0,1,2].all fun a => [-3,-2,-1,0,1,2,3].all fun b =>
    [-2,-1,0,1,2].all fun c => (List.range 5).all (check ⟨a,b,c⟩)) = true := by native_decide

end GamelibTest.Quadratic
