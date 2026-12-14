import Gamelib.Space.Traffic

open Gamelib
namespace TrafficTest

def crossing : Traffic (Fin 2) String where
  plan := PhasePlan.periodic fun _ => ⟨⟨0,0,3,4⟩,[]⟩
  obstacles := ["cart"]
  extent _ := (1,1)
  anchor phase _ := if phase == 0 then (1,0) else (1,2)

#guard crossing.plan.advance (1,1) (0,0,1) (.east 2) == some (1,2,1)
#guard crossing.advance (1,1) (0,0,1) (.east 2) == none
#guard crossing.advance (1,1) (0,1,1) .wait == none
#guard crossing.advance (1,1) (0,0,1) .wait == some (1,0,1)
#guard crossing.route (1,1) (0,0,1) (2,1) [.east 2,.wait] 2 == .unreachable
#guard crossing.route (1,1) (0,1,0) (1,0) [.wait] 1 == .unreachable
#guard crossing.route (1,1) (0,0,1) (2,1) [.east 2,.north 1,.south 1] 5 ==
  .found [.south 1,.south 1,.east 2,.north 1,.north 1]

def narrow : Traffic (Fin 2) String :=
  { crossing with plan := PhasePlan.periodic fun _ => ⟨⟨0,0,3,3⟩,[]⟩ }
#guard narrow.route (1,1) (0,0,1) (2,1) [.east 2,.north 1,.south 1] 18 == .unreachable

def swap : Traffic (Fin 2) String :=
  { crossing with anchor := fun phase _ => if phase == 0 then (2,1) else (0,1) }

#guard swap.conflicts (1,1) (0,0,1) (1,2,1) == [("cart",1/4,3/4)]
#guard swap.conflicts (1,1) (0,0,0) (1,2,0) == []
#guard swap.conflicts (1,1) (0,0,1) (1,1,1) == [("cart",1/3,1)]
#guard swap.conflicts (2,1) (0,0,1) (1,0,1) == [("cart",0,1)]

-- Two adjacent actors moving together keep their shared edge.
def convoy : Traffic (Fin 2) String :=
  { crossing with anchor := fun phase _ => if phase == 0 then (1,1) else (2,1) }
#guard convoy.advance (1,1) (0,0,1) (.east 1) == some (1,1,1)

private def cells : List Point2 := (List.range 9).map fun i => (i%3,i/3)

-- Relative speeds are integers from -4 through 4. Every boundary time
-- is a multiple of 1/12, so the twelve open intervals suffice.
private def check (p q r s : Point2) : Bool :=
  let pos := fun (t a b : Nat) => (24-t)*a+t*b
  let expected := (List.range 12).any fun k =>
    let t := 2*k+1
    let overlap := fun (a b : Nat) => a < b+24 && b < a+24
    overlap (pos t p.1 q.1) (pos t r.1 s.1) &&
      overlap (pos t p.2 q.2) (pos t r.2 s.2)
  let world := { crossing with anchor := fun phase _ => if phase == 0 then r else s }
  (world.contact (1,1) (0,p) (1,q) "cart").isSome == expected

#guard cells.all fun p => cells.all fun q => cells.all fun r => cells.all (check p q r)
end TrafficTest
