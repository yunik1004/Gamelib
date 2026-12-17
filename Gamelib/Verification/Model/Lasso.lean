import Gamelib.Verification.Model.Basic
import Gamelib.Verification.Model.Formula
import Std.Data.HashSet

namespace Gamelib

inductive LTL (S : Type) where
  | atom (p : S → Bool)
  | neg (p : LTL S)
  | both (p q : LTL S)
  | next (p : LTL S)
  | untilOp (p q : LTL S)

namespace LTL
variable {S : Type}
def eventually (p : LTL S) := untilOp (.atom fun _ => true) p
def always (p : LTL S) := neg (eventually (neg p))
def implies (p q : LTL S) := neg (both p (neg q))

def onPositions (read : Nat → S) : LTL S → CTL Nat
  | .atom p => .atom (p ∘ read)
  | .neg p => .neg (onPositions read p)
  | .both p q => .both (onPositions read p) (onPositions read q)
  | .next p => .ex (onPositions read p)
  | .untilOp p q => .eu (onPositions read p) (onPositions read q)
end LTL

/-- An infinite trace with a finite prefix and a nonempty repeating suffix. -/
structure Lasso (S : Type) where
  stem : List S
  first : S
  rest : List S := []

namespace Lasso
variable {S : Type} (l : Lasso S)
def loop := l.first :: l.rest
def positions := (l.stem ++ l.loop).toArray
def read (i : Nat) :=
  if i < l.stem.length then l.stem[i]?.getD l.first
  else l.loop[(i-l.stem.length) % l.loop.length]?.getD l.first

theorem periodic (i : Nat) (h : l.stem.length ≤ i) :
    l.read (i+l.loop.length) = l.read i := by
  have h' : ¬i + l.loop.length < l.stem.length := by omega
  have eq : i+l.loop.length-l.stem.length = i-l.stem.length+l.loop.length := by omega
  simp [read,h',Nat.not_lt.mpr h,eq]

private def graph : Model Nat :=
  let n := l.positions.size
  let back := l.stem.length
  ⟨List.range n,fun i => [if i+1 < n then i+1 else back]⟩

private def edgesFollow [DecidableEq S] (m : Model S) (known : S → Bool) :=
  let xs := l.positions
  let states := l.graph
  states.states.all fun i =>
    let s := xs[i]?.getD l.first
    known s && (states.next i).all fun j =>
      (m.successors s).contains (xs[j]?.getD l.first)

def follows [DecidableEq S] (m : Model S) :=
  m.valid && l.edgesFollow m m.states.contains

def followsIndexed [DecidableEq S] [Hashable S] (m : Model S) :=
  m.indexedValid && l.edgesFollow m (Std.HashSet.ofList m.states).contains

theorem followsIndexed_eq [DecidableEq S] [Hashable S] (m : Model S) :
    l.followsIndexed m = l.follows m := by
  simp [followsIndexed,follows,edgesFollow,Model.indexedValid_eq,Std.HashSet.contains_ofList]

private def wrap (stem period i : Nat) :=
  if i < stem then i else stem + (i-stem) % period

/-- The position in the stored prefix and loop at time i. -/
def position (i : Nat) := wrap l.stem.length l.loop.length i

/-- Scan backward. The last entry describes the next instant. -/
def fillUntil (stay goal : Nat → Bool) : Nat → Array Bool → Array Bool
  | 0, a => a
  | k+1, a => fillUntil stay goal k
      (a.push (goal k || (stay k && a.back?.getD false)))

private inductive Series where
  | pointwise (f : Nat → Bool)
  | table (stem period : Nat) (values : Array Bool)

private def Series.get (s : Series) (i : Nat) : Bool :=
  match s with
  | .pointwise f => f i
  | .table stem period a => a[stem + 2*period - wrap stem period i]?.getD false

/-- Materialize each until table once before its parent reads any entries. -/
private def series (xs : Array S) (stem period : Nat) : LTL S → Series
  | .atom p => .pointwise fun i => p (xs[wrap stem period i]?.getD l.first)
  | .neg p =>
    let a := series xs stem period p
    .pointwise fun i => !a.get i
  | .both p q =>
    let a := series xs stem period p
    let b := series xs stem period q
    .pointwise fun i => a.get i && b.get i
  | .next p =>
    let a := series xs stem period p
    .pointwise fun i => a.get (i+1)
  | .untilOp p q =>
    let a := series xs stem period p
    let b := series xs stem period q
    .table stem period (fillUntil a.get b.get (stem + 2*period) #[false])

/-- Evaluate at any time, including after the first loop. -/
def evaluate (p : LTL S) :=
  (l.series l.positions l.stem.length l.loop.length p).get

theorem evaluate_atom (p : S → Bool) (i : Nat) :
    l.evaluate (.atom p) i = p (l.positions[l.position i]?.getD l.first) := rfl

theorem position_eq (i : Nat) : l.position i =
    if i < l.stem.length then i else l.stem.length + (i-l.stem.length) % l.loop.length := rfl

def holds (p : LTL S) : Bool := l.evaluate p 0

def weakFair (enabled taken : S → Bool) := !(l.loop.all enabled) || l.loop.any taken
def strongFair (enabled taken : S → Bool) := !(l.loop.any enabled) || l.loop.any taken

theorem strongFair_iff (enabled taken : S → Bool) :
    l.strongFair enabled taken ↔ (∃ s ∈ l.loop, enabled s) → ∃ s ∈ l.loop, taken s := by
  simp [strongFair,List.any_eq_true,← Bool.not_eq_true]
  grind

end Lasso
end Gamelib
