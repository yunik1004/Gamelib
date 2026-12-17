import Gamelib.Simulation.SlotCraft

open Gamelib SlotBag
namespace SlotCraftTest

def bag : SlotBag Nat Bool := ⟨[0,1,0], fun i k => if i = 0 || k then 2 else 0⟩
def empty : State Nat Bool := fun _ => none
def full : State Nat Bool := fun _ => some (true,2)

#guard
  let slots : SlotBag Nat Bool := ⟨List.range 6000,fun _ _ => 1⟩
  (slots.craft empty ⟨[],[(true,6001)]⟩).isNone

-- Trying true in slot zero first would block false. Backtrack to slot one.
#guard (bag.craft empty ⟨[],[(true,2),(false,1)]⟩).any fun t =>
  t 0 == some (false,1) && t 1 == some (true,2)
#guard (bag.craft full ⟨[(true,1),(true,1)],[(false,2)]⟩).any fun t =>
  t 0 == some (false,2) && t 1 == some (true,2)
#guard (bag.craft full ⟨[(true,1)],[(false,1)]⟩).isNone
#guard (bag.craft full ⟨[(true,5)],[(true,2)]⟩).isNone
#guard (bag.craft full ⟨[(true,4)],[]⟩).any fun t => (bag.items t).isEmpty
#guard (bag.craft empty ⟨[],[(true,1),(true,2)]⟩).any fun t =>
  t 0 == some (true,2) && t 1 == some (true,1)

def noSlots : SlotBag Unit Bool := ⟨[], fun _ _ => 1⟩
#guard (noSlots.craft (fun _ => none) ⟨[],[(false,0)]⟩).isSome
#guard (noSlots.craft (fun _ => none) ⟨[],[(false,1)]⟩).isNone

def bulk : SlotBag Nat Bool := ⟨[1,2], fun _ _ => 1000000000000⟩
#guard (bulk.craft empty ⟨[],[(true,1000000000001)]⟩).any fun t =>
  t 1 == some (true,1000000000000) && t 2 == some (true,1)

-- Enumerate both counts directly, including every partially filled cell.
def pairs := (List.range 3).flatMap fun x => (List.range 3).map fun y => (x,y)

def options (p : Nat × Nat) :=
  pairs.filter fun (x,y) => (x == 0 || y == 0) && x ≤ p.1 && y ≤ p.2

def agrees (a b c : Nat × Nat) : Bool :=
  let layouts := (options a).flatMap fun x => (options b).flatMap fun y =>
    (options c).map fun z => (x.1+y.1+z.1, x.2+y.2+z.2)
  let rule : SlotBag Nat Bool := ⟨[0,1,2], fun i k =>
    let p := if i = 0 then a else if i = 1 then b else c
    if k then p.1 else p.2⟩
  (List.range 7).all fun x => (List.range 7).all fun y =>
    match rule.craft empty ⟨[],[(true,x),(false,y)]⟩ with
    | none => !layouts.contains (x,y)
    | some t => layouts.contains (x,y) && rule.valid t &&
      Exchange.amount (rule.items t) true == x && Exchange.amount (rule.items t) false == y

#guard pairs.all fun a => pairs.all fun b => pairs.all (agrees a b)

def pocket (i : Nat) := i == 0

-- A protected stack cannot fund a cost, even if the recipe would return it.
#guard (bag.craftWithin pocket full ⟨[(true,3)],[(true,3)]⟩).isNone
#guard (bag.craftWithin pocket full ⟨[(true,2)],[(false,2)]⟩).any fun t =>
  t 0 == some (false,2) && t 1 == full 1 && t 7 == full 7
#guard (bag.craftWithin (fun _ => false) empty ⟨[],[(true,1)]⟩).isNone
#guard (bag.craftWithin (fun _ => false) full ⟨[],[]⟩).any fun t =>
  t 0 == full 0 && t 1 == full 1
#guard (bag.craftWithin (fun i => i == 1) empty ⟨[],[(false,1)]⟩).isNone
#guard (bag.craftWithin pocket (fun _ => some (false,1)) ⟨[],[]⟩).isNone
#guard (bag.craftWithin (fun _ => true) full ⟨[],[]⟩).any fun t => t 7 == full 7

def layouts : List (State Nat Bool) :=
  (options (2,2)).flatMap fun a => (options (2,0)).map fun b i =>
    let (x,y) := if i = 0 then a else b
    if x > 0 then some (true,x) else if y > 0 then some (false,y) else none

def checkLocks (s : State Nat Bool) (allow : Nat → Bool) (cost grant : Nat) : Bool :=
  let count := fun (t : State Nat Bool) (k : Bool) =>
    ([0,1].map fun i => match t i with
      | some (j,n) => if j == k then n else 0
      | none => 0).sum
  let legal := fun (t : State Nat Bool) =>
    ([0,1].all fun i => allow i || s i == t i) &&
      count t true + cost == count s true && count t false == count s false + grant
  let available := count (fun i => if allow i then s i else none) true
  match bag.preview allow s ⟨[(true,cost)],[(false,grant)]⟩ with
  | .ok t => bag.valid t && legal t
  | .error (.invalidLocked _) => false
  | .error (.missing xs) =>
    cost > available && xs == [(true,cost-available)] && !layouts.any legal
  | .error .noLayout => cost ≤ available && !layouts.any legal

#guard layouts.all fun s => [true,false].all fun a => [true,false].all fun b =>
  (List.range 5).all fun cost => (List.range 3).all fun grant =>
    checkLocks s (fun i => if i = 0 then a else b) cost grant

-- Thirty-two kinds compete for 31 slots. The last kind fits anywhere.
def crowded (extra : Bool) : SlotBag Nat Nat :=
  ⟨List.range 33, fun i k => if i < 31 || k = 32 || extra && i == 32 then 1 else 0⟩

def shipment : Exchange Nat := ⟨[], (List.range 33).map (·,1)⟩
#guard ((crowded false).craft (fun _ => none) shipment).isNone
#guard ((crowded true).craft (fun _ => none) shipment).any fun t =>
  t 31 == some (32,1) && t 32 == some (31,1) &&
    (List.range 31).all fun i => t i == some (i,1)

-- Every kind fits alone. The shared slots hold at most 40 units in total.
def shared : SlotBag Nat Nat :=
  ⟨List.range 11, fun i k => if i < 10 && k < 5 then 4 else if k = 5 then 12 else 0⟩
def order (n : Nat) : Exchange Nat :=
  ⟨[], (List.range 5).map (·,n) ++ [(5,1)]⟩
#guard (shared.craft (fun _ => none) (order 9)).isNone
#guard (shared.craft (fun _ => none) (order 8)).isSome

def recipe : Exchange Bool := ⟨[(false,0),(true,2),(false,1),(true,2)],[(true,9)]⟩

#guard bag.preview pocket full recipe matches .error (.missing [(false,1),(true,2)])
#guard bag.preview pocket full ⟨[],[(false,1)]⟩ matches .error .noLayout
#guard bag.preview pocket (fun _ => some (false,1)) recipe matches .error (.invalidLocked 1)
#guard bag.preview (fun _ => false) (fun _ => some (true,0)) recipe matches
  .error (.invalidLocked 0)
#guard bag.preview pocket full ⟨[(true,2)],[(false,1)]⟩ matches .ok _

-- Compare every shortage with independent totals, including repeated costs,
-- zero costs and a grant of the same kind as the missing ingredient.
def checkShortfalls (x y a b c : Nat) : Bool :=
  let e : Exchange Bool := ⟨[(true,a),(false,b),(true,c)],[(false,7)]⟩
  let stock := fun k : Bool => if k then x else y
  let first := if a+c > x then [(true,a+c-x)] else []
  let second := if b > y then [(false,b-y)] else []
  e.shortfalls stock == first ++ second

#guard (List.range 5).all fun x => (List.range 5).all fun y =>
  (List.range 5).all fun a => (List.range 5).all fun b =>
    (List.range 5).all fun c => checkShortfalls x y a b c

end SlotCraftTest
