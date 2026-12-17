import Gamelib.Simulation.StackBag.Batch

namespace GamelibTest.StackPickup
open Gamelib

private def bag : StackBag String := ⟨3, fun k =>
  if k == "fruit" then 4 else if k == "jam" then 1 else 0⟩
private def items := [("fruit",2),("jam",1),("fruit",3)]

-- All three slots are occupied. Merging fruit leaves room for three more units.
#guard (bag.roomFor items "fruit").toOption == some 3
#guard (bag.pickup items "fruit" 0).toOption == some ⟨0,0⟩
#guard (bag.pickup items "fruit" 3).toOption == some ⟨3,0⟩
#guard (bag.pickup items "fruit" 4).toOption == some ⟨3,1⟩
#guard (bag.pickup items "jam" 1).toOption == some ⟨0,1⟩
#guard (bag.pickup [("jam",1)] "fruit" 9).toOption == some ⟨8,1⟩
#guard (bag.pickup [("rock",0)] "rock" 2).toOption == some ⟨0,2⟩
#guard (bag.pickup [("fruit",4)] "fruit" 9).toOption == some ⟨8,1⟩
#guard (bag.pickup [] "fruit" (10^80)).toOption == some ⟨12,10^80 - 12⟩
#guard bag.pickup [("rock",1),("jam",5)] "fruit" 0 matches .error (.excluded "rock")
#guard bag.pickup [("fruit",13)] "fruit" 1 matches .error (.full 4 3)

-- Pack the accepted count in first-occurrence order, even if a zero row
-- names the picked kind before its first positive count.
#guard (bag.applyPickup items "fruit" 7).toOption ==
  some ([("fruit",8),("jam",1)],⟨3,4⟩)
#guard (bag.applyPickup items "jam" 1).toOption ==
  some ([("fruit",5),("jam",1)],⟨0,1⟩)
#guard (bag.applyPickup [("jam",1)] "fruit" 2).toOption ==
  some ([("jam",1),("fruit",2)],⟨2,0⟩)
#guard (bag.applyPickup [("fruit",0),("jam",1)] "fruit" 2).toOption ==
  some ([("fruit",2),("jam",1)],⟨2,0⟩)
#guard (bag.applyPickup [] "rock" 3).toOption == some ([],⟨0,3⟩)
#guard bag.applyPickup [("rock",1),("jam",5)] "fruit" 0 matches .error (.excluded "rock")
#guard bag.applyPickup [("fruit",13)] "jam" 1 matches .error (.full 4 3)

#guard
  letI : Hashable String := ⟨fun _ => 0⟩
  let rows := [("fruit",0),("jam",1),("jam",1)]
  (bag.applyPickupIndexed rows "fruit" 7).toOption == some ([("fruit",4),("jam",2)],⟨4,3⟩)
#guard bag.roomForIndexed [("rock",1),("jam",5)] "fruit" matches .error (.excluded "rock")
#guard bag.pickupIndexed [("fruit",13)] "jam" 0 matches .error (.full 4 3)
#guard bag.applyPickupIndexed [("rock",1),("sand",1)] "fruit" 5 matches .error (.excluded "rock")

#guard
  let warehouse : StackBag Nat := ⟨100001,fun _ => 3⟩
  let same := List.replicate 100000 (0,3)
  Exchange.amount same 0 == 300000 &&
    (warehouse.applyPickupIndexed same 0 5).toOption == some ([(0,300003)],⟨3,2⟩)

#guard
  let warehouse : StackBag Nat := ⟨100000,fun _ => 3⟩
  let distinct := (List.range 100000).map fun k => (k,2)
  (warehouse.applyPickupIndexed distinct 0 4).toOption == some ((0,3) :: distinct.tail,⟨1,3⟩)

-- Assign every possible number of slots to the other kind. Among feasible
-- splits, the most remaining units of the pickup kind determine the answer.
private def agrees (slots cap other held occupied : Nat) : Bool :=
  let rule : StackBag Bool := ⟨slots, fun k => if k then cap else other⟩
  let rows := [(true,held/2),(false,occupied),(true,held-held/2)]
  let choices := (List.range (slots+1)).filterMap fun i =>
    if occupied ≤ i*other && held ≤ (slots-i)*cap then some ((slots-i)*cap - held) else none
  (rule.roomFor rows true).toOption == choices.max? &&
    (rule.roomForIndexed rows true).toOption == choices.max? &&
    (List.range 6).all fun offered =>
      let expected := choices.max?.map fun room =>
        let taken := min offered room
        StackBag.Pickup.mk taken (offered - taken)
      let applied := expected.map fun p =>
        ([(true,held+p.accepted),(false,occupied)].filter (fun x => 0 < x.2),p)
      (rule.pickup rows true offered).toOption == expected &&
        (rule.pickupIndexed rows true offered).toOption == expected &&
        (rule.applyPickupIndexed rows true offered).toOption == applied &&
        (rule.applyPickup rows true offered).toOption == applied

#guard (List.range 5).all fun slots =>
  (List.range 4).all fun cap => (List.range 4).all fun other =>
    (List.range 7).all fun held => (List.range 7).all fun occupied =>
      agrees slots cap other held occupied

example {K : Type} [DecidableEq K] [Hashable K] (s : StackBag K) (opening offers : List (K × Nat)) :
    s.applyPickupsIndexed opening offers = s.applyPickups opening offers :=
  s.applyPickupsIndexed_eq opening offers

private def invalid := [("rock",1),("jam",4),("rock",1)]
#guard (bag.applyPickups invalid []).toOption == some (invalid,[])
#guard (bag.applyPickupsIndexed invalid []).toOption == some (invalid,[])
#guard bag.applyPickups invalid [("fruit",0)] matches .error (.excluded "rock")
#guard bag.applyPickupsIndexed invalid [("fruit",0)] matches .error (.excluded "rock")
#guard bag.applyPickupsIndexed [("jam",4)] [("fruit",1)] matches .error (.full 4 3)

-- Opening zeros reserve a position only through the first offer.
#guard
  letI : Hashable String := ⟨fun _ => 0⟩
  let rows := [("fruit",0),("jam",1),("jam",1)]
  let offers := [("fruit",2),("rock",5),("fruit",3),("jam",0)]
  let result := bag.applyPickupsIndexed rows offers
  result.toOption == some ([("fruit",4),("jam",2)],[⟨2,0⟩,⟨0,5⟩,⟨2,1⟩,⟨0,0⟩]) &&
    (bag.applyPickupsIndexed rows (("fruit",0) :: offers)).toOption ==
      some ([("jam",2),("fruit",4)],[⟨0,0⟩,⟨2,0⟩,⟨0,5⟩,⟨2,1⟩,⟨0,0⟩])

#guard (bag.applyPickupsIndexed [] [("rock",1),("jam",0),("fruit",1),("jam",1)]).toOption ==
  some ([("fruit",1),("jam",1)],[⟨0,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩])

-- Try every transfer size and every split of slots after each offer.
private def batchAgrees (slots cap other x y a b : Nat) : Bool :=
  let rule : StackBag Bool := ⟨slots,fun k => if k then cap else other⟩
  let rows := [(true,x/2),(false,y),(true,x-x/2)]
  let offers := [(true,a),(false,b),(true,2)]
  let fits := fun u v => (List.range (slots+1)).any fun i =>
    u ≤ i*cap && v ≤ (slots-i)*other
  let best := fun (n : Nat) (ok : Nat → Bool) => ((List.range (n+1)).filter ok).max?
  let expected : Option (List (Bool × Nat) × List StackBag.Pickup) := do
    let p ← best a (fun n => fits (x+n) y)
    let q ← best b (fun n => fits (x+p) (y+n))
    let r ← best 2 (fun n => fits (x+p+n) (y+q))
    let out := [(true,x+p+r),(false,y+q)].filter (fun row => 0 < row.2)
    return (if x+p == 0 then out.reverse else out,[⟨p,a-p⟩,⟨q,b-q⟩,⟨r,2-r⟩])
  (rule.applyPickups rows offers).toOption == expected &&
    (rule.applyPickupsIndexed rows offers).toOption == expected

#guard (List.range 4).all fun slots =>
  (List.range 3).all fun cap => (List.range 3).all fun other =>
    (List.range 3).all fun x => (List.range 3).all fun y =>
      (List.range 4).all fun a => (List.range 4).all fun b => batchAgrees slots cap other x y a b

#guard
  let warehouse : StackBag Nat := ⟨100000,fun _ => 2⟩
  let offers := (List.range 100000).map fun k => (k,2)
  (warehouse.applyPickupsIndexed [] offers).toOption ==
    some (offers,List.replicate 100000 ⟨2,0⟩)

end GamelibTest.StackPickup
