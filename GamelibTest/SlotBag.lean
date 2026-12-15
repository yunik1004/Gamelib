import Gamelib.Simulation.SlotBag
import Gamelib.Simulation.StackBag

open Gamelib SlotBag
namespace SlotBagTest

def bag : SlotBag Nat Bool := ⟨[0,1,2,1], fun i k =>
  if i = 0 then (if k then 1 else 0) else 3⟩

def start : State Nat Bool
  | 1 => some (true,3)
  | 2 => some (false,1)
  | _ => none

def path : List (Action Nat) :=
  [⟨1,0,.move 1⟩,⟨1,2,.swap⟩,⟨0,2,.move 1⟩]

#guard bag.valid start
#guard bag.items start == [(true,3),(false,1)]
#guard ((bag.system start).runFrom start path).any fun out =>
  out.signals == path && out.state 0 == none && out.state 1 == some (false,1) &&
    out.state 2 == some (true,3) && bag.valid out.state
#guard ((bag.system start).runFrom start (path ++ [⟨1,0,.swap⟩])).isNone
#guard bag.applyEdit start ⟨3,1,.swap⟩ matches .error (.unknown 3)
#guard bag.applyEdit start ⟨1,3,.move 1⟩ matches .error (.unknown 3)
#guard bag.applyEdit start ⟨1,1,.swap⟩ matches .error .sameSlot
#guard bag.applyEdit start ⟨0,1,.move 1⟩ matches .error .quantity
#guard bag.applyEdit start ⟨1,0,.move 0⟩ matches .error .quantity
#guard bag.applyEdit start ⟨1,0,.move 4⟩ matches .error .quantity
#guard bag.applyEdit start ⟨1,2,.move 1⟩ matches .error .differentKind
#guard bag.applyEdit start ⟨1,0,.move 2⟩ matches .error (.invalid 0)
#guard bag.applyEdit start ⟨0,2,.swap⟩ matches .error (.invalid 0)
#guard !(bag.valid fun _ => some (true,0))
#guard !(bag.valid fun _ => some (true,2))

-- The same totals fit two unrestricted slots, but the quick slot cannot hold fruit.
def free : StackBag Bool := ⟨2, fun _ => 3⟩
#guard free.occupancy (bag.items start) matches .ok 2
#guard bag.applyEdit start ⟨2,0,.move 1⟩ matches .error (.invalid 0)

def cells : List (Cell Bool) :=
  [none, some (false,1), some (false,2), some (false,3),
    some (true,1), some (true,2), some (true,3)]

-- Enumerate legal final pairs by item balance instead of applying the edit.
def amount (x : Cell Bool) (k : Bool) := if let some (j,n) := x then
  if j = k then n else 0 else 0

def result (x y u v : Cell Bool) : Edit → Bool
  | .swap => u == y && v == x
  | .move n => n > 0 && [true,false].any fun k =>
    [true,false].all fun j =>
      let n' := if k == j then n else 0
      amount u j + n' == amount x j && amount v j == amount y j + n'

def agrees (i j : Nat) (x y : Cell Bool) (edit : Edit) : Bool :=
  let s := fun k => if k = i then x else if k = j then y else none
  let expected := cells.flatMap fun u => cells.filterMap fun v =>
    if bag.accepts i u && bag.accepts j v && result x y u v edit then some (u,v) else none
  let actual := (bag.applyEdit s ⟨i,j,edit⟩).toOption.map fun t => (t i,t j)
  expected == actual.toList

#guard [(0,1),(1,0),(1,2)].all fun (i,j) =>
  (cells.filter (bag.accepts i)).all fun x =>
  (cells.filter (bag.accepts j)).all fun y =>
    (.swap :: (List.range 5).map Edit.move).all (agrees i j x y)

end SlotBagTest
