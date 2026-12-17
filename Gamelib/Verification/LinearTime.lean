import Gamelib.Core.Foundation.Sum
import Gamelib.Verification.Model.Shortest
import Gamelib.Verification.Replay
import Gamelib.Verification.Recurrence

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

open Tableau
variable [DecidableEq S] [Hashable S]

private def product (m : Model S) (table : Table S) : Std.HashMap (Node S) (List (Node S)) := Id.run do
  let mut edges : Std.HashMap (Node S) (List (Node S)) := ∅
  for s in m.states do
    for u in m.successors s do
      for b in table.letters do
        let src := (s,table.previous s (u,b))
        edges := edges.insert src ((u,b)::edges.getD src [])
  return edges

private structure Traversal (S : Type) [DecidableEq S] [Hashable S] where
  paths : Std.HashMap S (List S)
  incoming : Std.HashMap S (List S)
  order : List S

/-- First Kosaraju pass. An entry carries the reversed stem. An exit records
the finishing order. Each reachable edge adds one entry to the stack. -/
private def traverse (next : S → List S) (roots : List S) (cost : Nat) :
    Traversal S := Id.run do
  let mut stack : List (S × Option (List S)) := roots.map (·,some [])
  let mut paths : Std.HashMap S (List S) := ∅
  let mut incoming : Std.HashMap S (List S) := ∅
  let mut order := []
  for _ in [:2*cost] do
    let (s,frame)::tail := stack | break
    stack := tail
    match frame with
    | none => order := s::order
    | some path =>
      if paths.contains s then continue
      paths := paths.insert s path
      stack := (s,none)::stack
      let longer := some (s::path)
      for u in next s do
        incoming := incoming.insert u (s::incoming.getD u [])
        stack := (u,longer)::stack
  return ⟨paths,incoming,order⟩

private def trace (next : S → List S) (group stem : List S) (first : S)
    (visits : List (S → Bool)) : Option (Lasso S) := do
  let inside := Std.HashSet.ofList group
  let graph : Model S := ⟨group,fun s => (next s).filter inside.contains⟩
  let mut path := #[]
  let mut s := first
  for v in visits do
    if v s then continue
    let segment ← graph.shortest s v
    path := path ++ segment.toArray
    s ← segment.getLast?
  -- Force a nonempty cycle even when all obligations hold at the entry.
  let u ← (graph.next s).head?
  let back ← graph.shortest u (· == first)
  return ⟨stem.reverse,first,((path.push u) ++ back.toArray).toList.dropLast⟩

/-- The reverse pass visits components in source order. Assign descending
ranks and record one missing obligation for each rejected component. -/
private def search (m : Model S) (start : S) (p : LTL S) (budget : Nat) :
    Except TemporalError (Sum (Certificate S) (Lasso S)) := do
  unless m.indexedValid do throw .invalidModel
  unless m.states.contains start do throw .unknownStart
  let cost := (m.states.length + sumBy (fun s => (m.successors s).length) m.states) * choices p
  if budget < cost then throw (.budget cost)
  let table := compile p
  let roots := (table.letters.map (start,·)).filter fun x => !table.read x
  let edges := product m table
  let next := fun x => edges.getD x []
  let walk := traverse next roots cost
  let visits := table.obligations
  let mut ranks : Std.HashMap (Node S) Nat := ∅
  let mut missing := #[]
  for s in walk.order do
    if ranks.contains s then continue
    let rank := cost - missing.size
    let mut group := []
    let mut stack := [s]
    for _ in [:cost+1] do
      let u::tail := stack | break
      stack := tail
      if ranks.contains u then continue
      ranks := ranks.insert u rank
      group := u::group
      for w in walk.incoming.getD u [] do
        stack := w::stack
    let skip := visits.findIdx fun v => !(group.any v)
    if skip == visits.length && (group.length > 1 || (next s).contains s) then
      let some stem := walk.paths.get? s | throw .invalidWitness
      let some l := trace next group stem s visits | throw .invalidWitness
      return .inr ⟨l.stem.map Prod.fst,l.first.1,l.rest.map Prod.fst⟩
    missing := missing.push skip
  return .inl ⟨ranks.get?,fun i => missing[cost-i]?.getD 0⟩

end LTL

namespace Model
variable {S : Type} [DecidableEq S] [Hashable S] (m : Model S)

/-- Search all infinite paths from start for an LTL violation. The budget counts
product states plus edges. An error never counts as a successful verification. -/
def countertrace (start : S) (p : LTL S) (budget : Nat := 100000) :
    Except TemporalError (Option (Lasso S)) :=
  match LTL.search m start p budget with
  | .error e => .error e
  | .ok (.inl c) =>
    if m.indexedValid && m.states.contains start && c.verifies (LTL.Tableau.compile p) m start
    then .ok none else .error .invalidWitness
  | .ok (.inr l) =>
    if l.read 0 == start && l.followsIndexed m && !l.holds p then .ok (some l)
    else .error .invalidWitness

theorem countertrace_sound {start : S} {p : LTL S} {budget : Nat} {l : Lasso S}
    (h : m.countertrace start p budget = .ok (some l)) :
    l.read 0 = start ∧ l.follows m ∧ l.holds p = false := by
  unfold countertrace at h
  split at h
  · contradiction
  · split at h <;> cases h
  · split at h
    · rename_i checked
      cases h
      simpa [and_assoc,Lasso.followsIndexed_eq] using checked
    · contradiction

/-- Repeating the returned loop gives a legal infinite run that violates p. -/
theorem countertrace_run {start : S} {p : LTL S} {budget : Nat} {l : Lasso S}
    (h : m.countertrace start p budget = .ok (some l)) :
    m.Run start l.read ∧ ¬ p.Holds l.read 0 := by
  obtain ⟨rfl,edges,bad⟩ := m.countertrace_sound h
  exact ⟨l.run_of_follows edges,fun hp => by simp [(l.holds_iff p).mpr hp] at bad⟩

/-- A checked absence of counterexamples covers arbitrary infinite runs. -/
theorem countertrace_complete {start : S} {p : LTL S} {budget : Nat}
    (h : m.countertrace start p budget = .ok none)
    (run : Nat → S) (hr : m.Run start run) : p.Holds run 0 := by
  unfold countertrace at h
  split at h
  · contradiction
  · split at h
    · rename_i checked
      simp [indexedValid_eq] at checked
      exact LTL.Tableau.Certificate.verifies_sound _ checked.1.1 checked.1.2 checked.2 run hr
    · contradiction
  · split at h <;> cases h

/-- For a successful search, absence of a witness is equivalent to validity
on every run. Errors carry no verdict. -/
theorem countertrace_iff {start : S} {p : LTL S} {budget : Nat} {result : Option (Lasso S)}
    (h : m.countertrace start p budget = .ok result) :
    result = none ↔ ∀ run, m.Run start run → p.Holds run 0 := by
  constructor
  · rintro rfl
    exact m.countertrace_complete h
  · intro valid
    cases result with
    | none => rfl
    | some l =>
      obtain ⟨hr,bad⟩ := m.countertrace_run h
      exact (bad (valid l.read hr)).elim

end Model
end Gamelib

namespace Gamelib.Lasso
variable {S : Type} (l : Lasso S) (enabled taken : S → Bool)

theorem weakFair_iff_holds (i : Nat) :
    l.weakFair enabled taken = true ↔ (LTL.weakFair enabled taken).Holds l.read i := by
  simp only [weakFair,LTL.weakFair,LTL.implies_iff,
    infinitely_often_iff,eventually_always_iff]
  cases l.loop.all enabled <;> cases l.loop.any taken <;> decide

theorem strongFair_iff_holds (i : Nat) :
    l.strongFair enabled taken = true ↔ (LTL.strongFair enabled taken).Holds l.read i := by
  simp only [strongFair,LTL.strongFair,LTL.implies_iff,
    infinitely_often_iff]
  cases l.loop.any enabled <;> cases l.loop.any taken <;> decide

end Gamelib.Lasso
