import Gamelib.Logic.DesignDoc
import Std.Data.HashMap
import Std.Data.HashSet

/-! Diagnose invalid references and compare two versions of a design by key. -/

namespace Gamelib.DesignDoc

inductive Issue (K : Type) where
  | duplicate (key : K)
  | missing (consumer dependency : K)
  | failed (key : K) (source : String) (indices : List Nat)
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] [Hashable K]

private def index (rows : List (Row K)) := Std.HashMap.ofList (rows.map fun r => (r.key,r))

/-- Report structural errors in declaration order. Cyclic references are allowed. -/
def broken (rows : List (Row K)) : List (Issue K) := Id.run do
  let known := index rows
  let mut seen : Std.HashSet K := ∅
  let mut errors : Array (Issue K) := #[]
  for r in rows do
    if seen.contains r.key then errors := errors.push (.duplicate r.key)
    seen := seen.insert r.key
    for k in r.uses do
      unless known.contains k do errors := errors.push (.missing r.key k)
  return errors.toList

/-- Include failed samples alongside invalid keys. Unchecked rules remain in coverage. -/
def issues (rows : List (Row K)) : List (Issue K) :=
  broken rows ++ rows.filterMap fun r => match r.content.status? with
    | some (.tested ref _ (i::is)) => some (.failed r.key ref (i::is))
    | _ => none

/-- Follow reverse references breadth first. Include seeds in the result.
Each key occurs once, paired with its shortest distance from a seed. -/
def impact (rows : List (Row K)) (seeds : List K) : List (K × Nat) := Id.run do
  let mut reverse : Std.HashMap K (Array K) := ∅
  for r in rows do
    for k in r.uses do
      reverse := reverse.insert k ((reverse.getD k #[]).push r.key)
  let mut seen : Std.HashSet K := ∅
  let mut frontier := seeds.toArray
  let mut output := #[]
  for depth in [:rows.length+1] do
    if frontier.isEmpty then break
    let mut next := #[]
    for k in frontier do
      unless seen.contains k do
        seen := seen.insert k
        output := output.push (k,depth)
        for child in reverse.getD k #[] do next := next.push child
    frontier := next
  return output.toList

structure Edit (K : Type) where
  key : K
  before : Option (Row K)
  after : Option (Row K)
  deriving Repr, DecidableEq

/-- Subtract only measurements expressed in the same unit. -/
def Edit.delta (change : Edit K) : Option Rat := do
  let .parameter a u := (← change.before).content | none
  let .parameter b v := (← change.after).content | none
  guard (u = v)
  return b-a

structure Comparison (K : Type) where
  edits : List (Edit K)
  affected : List (K × Nat)
  deriving Repr, DecidableEq

/-- Reject ambiguous IDs and unresolved links. Compare labels, values, evidence
and ordered dependencies. Follow both old and new edges, including removed links.
The result lists potential dependents. Rerun their checks to establish behavior. -/
def diff (old new : List (Row K)) : Except (List (Issue K) × List (Issue K)) (Comparison K) := do
  let problems := (broken old,broken new)
  unless problems.1.isEmpty && problems.2.isEmpty do throw problems
  let a := index old
  let b := index new
  let keys := old.map (·.key) ++ new.filterMap fun r =>
    if a.contains r.key then none else some r.key
  let edits := keys.filterMap fun k =>
    if a.get? k == b.get? k then none else some (Edit.mk k (a.get? k) (b.get? k))
  return ⟨edits,impact (old ++ new) (edits.map (·.key))⟩

end Gamelib.DesignDoc
