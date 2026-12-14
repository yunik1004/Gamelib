import Gamelib
import Samples.Design
open Gamelib
namespace Samples

/-- The coordinate type excludes out-of-bounds cells. -/
abbrev Cell (w h : Nat) := Fin w × Fin h
abbrev Board (w h : Nat) (Piece : Type) := Cell w h → Option Piece

namespace Board
variable {w h : Nat} {Piece : Type}

def place (b : Board w h Piece) (p : Cell w h) (piece : Piece) :
    Option (Board w h Piece) :=
  if (b p).isSome then none else some fun q => if q = p then some piece else b q

def move (b : Board w h Piece) (legal : Cell w h → Cell w h → Piece → Bool)
    (src dst : Cell w h) : Option (Board w h Piece) := do
  let piece ← b src
  guard (legal src dst piece)
  let next ← place b dst piece
  return fun q => if q = src then none else next q
end Board

/-- Each holder and the hand can hold one object. -/
structure Rack (SlotId Object : Type) where
  hand : Option Object
  slots : SlotId → Option Object

def Rack.transfer {I O : Type} [DecidableEq I] (r : Rack I O) (i : I) : Option (Rack I O) :=
  if r.hand.isSome == (r.slots i).isSome then none else
    some ⟨r.slots i, fun j => if j = i then r.hand else r.slots j⟩

structure Ledger where
  balance : Nat
  arrears : Nat := 0
  deriving BEq, Repr

def Ledger.settle (l : Ledger) (income due : Nat) : Ledger :=
  let total := l.balance + income
  let owed := l.arrears + due
  ⟨total - owed, owed - total⟩

theorem Ledger.conservation (l : Ledger) (income due : Nat) :
    (l.settle income due).balance + l.arrears + due =
      l.balance + income + (l.settle income due).arrears := by
  simp [settle]
  omega

structure Senses where
  sight : Nat
  hearingThreshold : Nat
  memoryTicks : Nat

inductive Alert where
  | unaware | investigate (remaining : Nat) | tracking
  deriving BEq, Repr

def Senses.observe (s : Senses) (previous : Alert) (distance noise : Nat)
    (clear : Bool) : Alert :=
  if clear && distance ≤ s.sight then .tracking
  else if noise ≥ s.hearingThreshold || previous == .tracking then .investigate s.memoryTicks
  else match previous with
    | .investigate (n+2) => .investigate (n+1)
    | _ => .unaware

end Samples
