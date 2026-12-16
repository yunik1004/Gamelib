import Gamelib.Core.Compensation

namespace GamelibTest.Compensation
open Gamelib

private def empty : Compensation Nat := ⟨[],id⟩
#guard empty.minimumLoss 0 == 0
private def groups : Compensation Nat := ⟨[(5,1),(20,1),(10^40,0)],id⟩
#guard groups.minimumLoss 0 == 20
#guard groups.minimumLoss 15 == 5
#guard groups.minimumLoss 16 == 5
#guard groups.cost (groups.payment 5) == 15
#guard groups.recipients 5 == 1
#guard groups.recipients 4 == 2
#guard groups.recipients 20 == 0
#guard groups.minimumLoss 17 == 4
#guard groups.minimumLoss 24 == 1
#guard groups.minimumLoss 25 == 0
#guard groups.minimumLoss 26 == 0
private def repeated : Compensation Nat := ⟨[(5,1),(5,2)],id⟩
#guard repeated.recipients 4 == 3
#guard repeated.minimumLoss 14 == 1
#guard repeated.cost (repeated.payment 0) == 15
private def large : Compensation Nat := ⟨[(10^40,10^40)],id⟩
#guard large.minimumLoss (10^80-1) == 1
#guard large.minimumLoss (10^80) == 0

-- Enumerate every payment up to the largest possible loss for either group.
private def comparePlans (a b ca cb budget : Nat) : Bool :=
  let c : Compensation Bool := ⟨[(true,ca),(false,cb)],fun k => if k then a else b⟩
  let limit := c.minimumLoss budget
  let pay := c.payment limit
  let cost := fun x y => x*ca + y*cb
  let worst := fun x y => max (if ca = 0 then 0 else a-x) (if cb = 0 then 0 else b-y)
  let spent := cost (pay true) (pay false)
  let count := fun n => (if n < a then ca else 0) + (if n < b then cb else 0)
  c.recipients limit == count limit &&
    (limit == 0 || budget - spent < count (limit-1)) &&
    spent ≤ budget && worst (pay true) (pay false) == limit &&
    (List.range 4).all fun x => (List.range 4).all fun y =>
      (cost x y > budget || limit ≤ worst x y) &&
      (worst x y > limit || spent ≤ cost x y)

#guard (List.range 4).all fun a => (List.range 4).all fun b =>
  (List.range 3).all fun ca => (List.range 3).all fun cb =>
    (List.range 13).all fun budget => comparePlans a b ca cb budget

end GamelibTest.Compensation
