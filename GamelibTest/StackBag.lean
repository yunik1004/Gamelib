import Gamelib.Simulation.StackBag

open Gamelib
namespace StackBagTest

def bag : StackBag String := ⟨2, fun k => if k == "fruit" then 4 else if k == "jam" then 1 else 0⟩

def cook : Exchange String := ⟨[("fruit",2),("fruit",1)],[("jam",1)]⟩

#guard bag.settle [("jam",1),("fruit",3)] cook matches .ok [("jam",2)]
#guard bag.settle [("jam",1),("fruit",4)] cook matches .error (.full 3 2)
#guard bag.settle [("fruit",2)] cook matches .error .unfunded
#guard bag.settle [] ⟨[("jam",1)],[("jam",2)]⟩ matches .error .unfunded
#guard bag.settle [("fruit",1),("jam",1),("fruit",3)] ⟨[],[]⟩ matches
  .ok [("fruit",4),("jam",1)]
#guard bag.settle [("jam",3)] ⟨[("jam",1)],[]⟩ matches .ok [("jam",2)]
#guard bag.occupancy [("rock",0),("fruit",8)] matches .ok 2
#guard bag.occupancy [("fruit",9),("rock",1),("sand",1)] matches .error (.excluded "rock")
#guard bag.occupancy [("fruit",1000000000001)] matches .error (.full 250000000001 2)

-- Enumerate how many slots to give each kind, allowing idle slots.
def agrees (slots a b u v : Nat) : Bool :=
  let rule : StackBag Bool := ⟨slots, fun k => if k then a else b⟩
  let items := [(true,u/2),(false,v),(true,u-u/2)]
  let feasible := (List.range (slots+1)).filterMap fun n =>
    if (List.range (n+1)).any (fun i => u ≤ i*a && v ≤ (n-i)*b) then some n else none
  (rule.occupancy items).toOption == feasible.head?

#guard (List.range 5).all fun slots =>
  (List.range 4).all fun a => (List.range 4).all fun b =>
    (List.range 8).all fun u => (List.range 8).all fun v => agrees slots a b u v

end StackBagTest
