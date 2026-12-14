import Gamelib.Space.PhasePlan

open Gamelib
namespace PhasePlanTest

def corridor (closed : Bool) : FloorPlan :=
  ⟨⟨0,0,3,1⟩, if closed then [⟨1,0,1,1⟩] else []⟩

def doors := PhasePlan.periodic (fun t : Fin 3 => corridor (t == 0))
def moves : List GridMove := [.east 1,.wait]

#guard doors.route (1,1) (0,0,0) (2,0) moves 2 == .cutoff
#guard doors.route (1,1) (0,0,0) (2,0) moves 3 == .found [.wait,.east 1,.east 1]
#guard doors.route (1,1) (0,0,0) (2,0) [.east 1] 3 == .unreachable
#guard doors.route (1,1) (1,0,0) (2,0) moves 2 == .found [.east 1,.east 1]
#guard doors.follow (1,1) (2,0,0) [.east 1] == none
#guard doors.follow (1,1) (2,1,0) [.wait] == none
#guard doors.follow (1,1) (2,0,0) [.east 2] == some (0,2,0)
#guard doors.follow (1,1) (0,0,0) [.east 2] == none
#guard doors.follow (1,1) (0,1,0) [] == none
#guard doors.route (1,1) (0,0,0) (1,0) moves 2 == .found [.wait,.east 1]
#guard doors.route (2,1) (1,0,0) (1,0) moves 1 == .found [.east 1]
#guard doors.route (2,1) (2,0,0) (1,0) moves 3 == .unreachable

-- Landing on the left plate opens the gate for the rest of the path.
def plate : PhasePlan Bool where
  layout active := ⟨⟨0,0,4,1⟩, if active then [] else [⟨2,0,1,1⟩]⟩
  update active _ _ q := active || q == (0,0)

#guard plate.route (1,1) (false,1,0) (3,0) [.east 2,.wait] 4 == .unreachable
#guard plate.route (1,1) (false,1,0) (3,0) [.east 3,.west 1] 2 == .found [.west 1,.east 3]

-- Compute exact arrival times by propagating occupied cells one tick at a time.
private def free (mask t x : Nat) := !mask.testBit (3 * (t % 3) + x)

private def firstArrival (mask t : Nat) (frontier : List Nat) : Nat → Option Nat
  | 0 => if frontier.contains 2 then some 0 else none
  | fuel+1 =>
    if frontier.contains 2 then some 0 else
    let next := [0,1,2].filter fun x =>
      free mask t x && free mask (t+1) x &&
      frontier.any fun y => x ≤ y+1 && y ≤ x+1
    (firstArrival mask (t+1) next fuel).map Nat.succ

private def check (mask : Nat) : Bool :=
  let plan := PhasePlan.periodic fun t : Fin 3 =>
    let walls := [0,1,2].filter fun x => !free mask t.val x
    ⟨⟨0,0,3,1⟩,walls.map fun x => ⟨x,0,1,1⟩⟩
  ([0,1,2] : List (Fin 3)).all fun t =>
    let initial := if free mask t.val 0 then [0] else []
    let expected := firstArrival mask t.val initial 9
    match plan.route (1,1) (t,0,0) (2,0) [.east 1,.west 1,.wait] 9 with
    | .found path => expected == some path.length &&
        plan.follow (1,1) (t,0,0) path == some (Fin.ofNat 3 (t.val + path.length),2,0)
    | .unreachable => expected.isNone
    | _ => false

#guard (List.range 512).all check
end PhasePlanTest
