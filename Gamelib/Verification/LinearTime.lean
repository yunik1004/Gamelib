import Gamelib.Verification.Witness

namespace Gamelib

inductive TemporalError where
  | invalidModel
  | unknownStart
  | budget (required : Nat)
  | invalidWitness
  deriving DecidableEq, Repr

namespace LTL
variable {S : Type}

/-- If enabled eventually stays true then executions must recur. -/
def weakFair (enabled taken : S → Bool) : LTL S :=
  implies (eventually (always (.atom enabled))) (always (eventually (.atom taken)))

/-- If enabled recurs then executions must recur. -/
def strongFair (enabled taken : S → Bool) : LTL S :=
  implies (always (eventually (.atom enabled))) (always (eventually (.atom taken)))

private abbrev Node (S : Type) := S × Nat

/-- One bit per next or until occurrence. Given a successor's truth values,
the temporal equations determine the predecessor's bits uniquely. -/
private structure Table (S : Type) where
  size : Nat
  read : Node S → Bool
  previous : S → Node S → Nat
  visits : List (Node S → Bool)

private def compile : LTL S → Nat → Table S
  | .atom p, i => ⟨i,fun x => p x.1,fun _ _ => 0,[]⟩
  | .neg p, i =>
    let a := compile p i
    { a with read := fun x => !a.read x }
  | .both p q, i =>
    let a := compile p i
    let b := compile q a.size
    ⟨b.size,fun x => a.read x && b.read x,fun s t => a.previous s t ||| b.previous s t,
      a.visits ++ b.visits⟩
  | .next p, i =>
    let a := compile p (i+1)
    ⟨a.size,fun x => x.2.testBit i,
      fun s t => a.previous s t ||| (if a.read t then 2^i else 0),a.visits⟩
  | .untilOp p q, i =>
    let a := compile p (i+1)
    let b := compile q a.size
    let read := fun x : Node S => x.2.testBit i
    let previous := fun s t =>
      let mask := a.previous s t ||| b.previous s t
      let now := (s,mask)
      let holds := b.read now || (a.read now && read t)
      mask ||| (if holds then 2^i else 0)
    -- Exclude cycles that defer a true until obligation forever.
    ⟨b.size,read,previous,(fun x => !read x || b.read x)::(a.visits ++ b.visits)⟩

variable [DecidableEq S] [Hashable S]

private def product (m : Model S) (table : Table S) : Model (Node S) := Id.run do
  let masks := List.range (2^table.size)
  let mut edges : Std.HashMap (Node S) (List (Node S)) := ∅
  for s in m.states do
    for t in m.successors s do
      for k in masks do
        let src := (s, table.previous s (t,k))
        edges := edges.insert src ((t,k)::edges.getD src [])
  return ⟨m.states.flatMap fun s => masks.map (s,·), fun x => (edges.getD x []).reverse⟩

/-- Greatest region from which every acceptance set can be revisited. Product
dead ends have no continuation, even when the underlying game stutters. -/
private def recurrent (m : Model S) (visits : List (S → Bool)) : Option (List S) := do
  let mut live := m.states
  for _ in [:m.states.length+1] do
    let size := live.length
    for accept in visits do
      let set := Std.HashSet.ofList live
      let target := fun x => accept x && set.contains x && (m.next x).any set.contains
      live ← m.satisfying (.eu (.atom set.contains) (.atom target))
    if live.length == size then return live
  none

private def trace (m : Model S) (start : S) (visits : List (S → Bool)) :
    Option (Lasso S) := do
  let mut seen : Std.HashMap S Nat := ∅
  let mut path := #[]
  let mut s := start
  let rounds := m.states.length
  for _ in [:rounds+1] do
    if let some i := seen.get? s then
      return ⟨(path.extract 0 i).toList,s,(path.extract (i+1) path.size).toList⟩
    seen := seen.insert s path.size
    for accept in visits do
      let segment ← m.shortest s accept
      path := (path.push s) ++ segment.toArray
      let endpoint := segment.getLast?.getD s
      s ← (m.next endpoint).head?
  none

private def search (m : Model S) (start : S) (p : LTL S) (budget : Nat) :
    Except TemporalError (Option (Lasso S)) := do
  unless m.indexedValid do throw .invalidModel
  unless m.states.contains start do throw .unknownStart
  let table := compile p 0
  let cost := (m.states.length + (m.states.map fun s => (m.successors s).length).sum) * 2^table.size
  if budget < cost then throw (.budget cost)
  let graph := product m table
  let visits := if table.visits.isEmpty then [fun _ => true] else table.visits
  let some region := recurrent graph visits | throw .invalidWitness
  let some first := region.find? (fun x => x.1 == start && !table.read x) | return none
  let live := Std.HashSet.ofList region
  let subgraph : Model (Node S) := ⟨region,fun x => (graph.next x).filter live.contains⟩
  let some loop := trace subgraph first visits | throw .invalidWitness
  return some ⟨loop.stem.map Prod.fst,loop.first.1,loop.rest.map Prod.fst⟩

end LTL

namespace Model
variable {S : Type} [DecidableEq S] [Hashable S] (m : Model S)

/-- Search all infinite paths from start for an LTL violation. The budget counts
product states plus edges. An error never counts as a successful verification. -/
def countertrace (start : S) (p : LTL S) (budget : Nat := 100000) :
    Except TemporalError (Option (Lasso S)) :=
  match LTL.search m start p budget with
  | .ok (some l) =>
    if l.read 0 == start && l.followsIndexed m && !l.holds p then .ok (some l)
    else .error .invalidWitness
  | other => other

theorem countertrace_sound {start : S} {p : LTL S} {budget : Nat} {l : Lasso S}
    (h : m.countertrace start p budget = .ok (some l)) :
    l.read 0 = start ∧ l.follows m ∧ l.holds p = false := by
  unfold countertrace at h
  cases e : LTL.search m start p budget with
  | error => simp [e] at h
  | ok opt =>
    cases opt with
    | none => simp [e] at h
    | some witness =>
      simp [e] at h
      split at h
      · rename_i checked
        cases h
        simpa [and_assoc,Lasso.followsIndexed_eq] using checked
      · contradiction

end Model
end Gamelib
