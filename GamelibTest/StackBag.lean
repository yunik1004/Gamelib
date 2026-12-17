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

#guard
  let warehouse : StackBag Nat := ⟨6143,fun _ => 2⟩
  let items := (List.range 4096).map fun k => (k,2 + k % 2)
  warehouse.occupancy items matches .error (.full 6144 6143)

-- Enumerate how many slots to give each kind, allowing idle slots.
def agrees (slots a b u v : Nat) : Bool :=
  let rule : StackBag Bool := ⟨slots, fun k => if k then a else b⟩
  let items := [(true,u/2),(false,v),(true,u-u/2)]
  let feasible := (List.range (slots+1)).filterMap fun n =>
    if (List.range (n+1)).any (fun i => u ≤ i*a && v ≤ (n-i)*b) then some n else none
  (rule.occupancy items).toOption == feasible.head? &&
    (rule.occupancyIndexed items).toOption == feasible.head? &&
    StackBag.packIndexed items == StackBag.pack items

#guard (List.range 5).all fun slots =>
  (List.range 4).all fun a => (List.range 4).all fun b =>
    (List.range 8).all fun u => (List.range 8).all fun v => agrees slots a b u v

private inductive Kind where
  | seed | fruit | leaf | wax | stone | dust
  deriving DecidableEq

private instance : Hashable Kind := ⟨fun _ => 0⟩

private def pouch : StackBag Kind :=
  ⟨4,fun k => if k == .stone || k == .dust then 0 else 4⟩

private def opening : List (Kind × Nat) :=
  [(.seed,0),(.fruit,4),(.leaf,1),(.fruit,1)]

private def trade : Exchange Kind :=
  ⟨[(.fruit,3),(.fruit,2)],[(.wax,1),(.seed,2),(.fruit,1),(.wax,2)]⟩

#guard Exchange.readStock (fun _ => 0) (Exchange.indexAmounts opening) .fruit == 5
#guard Exchange.readStock (fun _ => 0) (Exchange.indexAmounts opening) .stone == 0
#guard StackBag.packIndexed opening == [(.fruit,5),(.leaf,1)]
#guard StackBag.packIndexed (opening ++ [(.seed,2)]) == [(.seed,2),(.fruit,5),(.leaf,1)]
#guard pouch.occupancyIndexed opening matches .ok 3
#guard (pouch.settleIndexed opening trade).toOption ==
  some [(.seed,2),(.fruit,1),(.leaf,1),(.wax,3)]
#guard pouch.occupancyIndexed [(.wax,20),(.dust,0),(.stone,1),(.dust,2)] matches
  .error (.excluded .dust)
#guard pouch.settleIndexed opening ⟨[(.leaf,2)],[(.stone,1),(.leaf,1)]⟩ matches
  .error .unfunded
#guard pouch.settleIndexed opening ⟨[],[(.wax,20),(.stone,1),(.dust,1)]⟩ matches
  .error (.excluded .stone)
#guard pouch.settleIndexed opening ⟨[],[(.wax,5)]⟩ matches .error (.full 5 4)
#guard pouch.settleIndexed [(.stone,2),(.fruit,20)] ⟨[(.stone,2),(.fruit,4)],[]⟩ matches
  .ok [(.fruit,16)]

private def warehouse : StackBag Nat := ⟨100000,fun _ => 3⟩
private def stock := (List.range 100000).map fun k => (k,2)

#guard StackBag.packIndexed stock == stock
#guard warehouse.occupancyIndexed stock matches .ok 100000
#guard (warehouse.settleIndexed stock ⟨stock,stock.reverse⟩).toOption == some stock
#guard warehouse.settleIndexed stock ⟨stock ++ [(99999,1)],stock⟩ matches .error .unfunded

end StackBagTest
