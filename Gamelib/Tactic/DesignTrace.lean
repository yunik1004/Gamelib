import Gamelib.Logic.RuleSuite
import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Data.Json
import Gamelib.Verification.DesignDiff

/-! Capture project-local Lean dependencies for revision and impact checks. -/

namespace Gamelib.DesignDoc
open Lean

/-- A portable snapshot of one elaborated declaration. The hash is a change
hint within a toolchain. It can collide and is not an equivalence proof. -/
structure Source where
  key : String
  revision : String
  uses : List String
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CaptureError where
  | unknown (name : Name)
  | outside (name : Name)
  | budget (next : Name)
  deriving Repr, DecidableEq

/-- Follow references in types and available bodies inside the given namespaces.
Include helpers, recursive definitions and proofs. A missing root or exhausted
declaration budget fails the whole capture. Keep the same scopes across revisions. -/
def capture (env : Environment) (scopes roots : List Name) (budget : Nat := 10000) :
    Except CaptureError (List Source) := do
  let localName := fun n => scopes.any (·.isPrefixOf (privateToUserName n))
  let mut todo := #[]
  let mut seen : NameSet := ∅
  for n in roots do
    unless localName n do throw (.outside n)
    unless seen.contains n do
      todo := todo.push n
      seen := seen.insert n
  let mut result : Array Source := #[]
  for i in [:budget] do
    let some n := todo[i]? | break
    let some c := env.find? n | throw (.unknown n)
    let mut links := #[]
    for dep in c.getUsedConstantsAsSet do
      if dep != n && localName dep then
        links := links.push dep
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push dep
    let signature := hash (c.type, c.value? true)
    result := result.push ⟨n.toString,toString signature,
      (links.qsort Name.lt).toList.map (·.toString)⟩
  if let some n := todo[result.size]? then throw (.budget n)
  return result.toList

/-- Merge evidence and inferred references by fully qualified name. Keep
manually supplied edges, including dependencies on external assets. -/
def attach (sources : List Source) (rows : List (Row String) := []) : List (Row String) :=
  let refs := Std.HashMap.ofList (sources.map fun s => (s.key,s))
  let keys := Std.HashSet.ofList (rows.map (·.key))
  let annotated := rows.map fun r => match refs.get? r.key with
    | none => r
    | some s =>
      { r with
        revision := r.revision ++ "#" ++ s.revision
        uses := r.uses ++ s.uses.filter (!r.uses.contains ·) }
  annotated ++ sources.filterMap fun s =>
    if keys.contains s.key then none else
      some {key := s.key, label := s.key, content := .declaration, revision := s.revision, uses := s.uses}

end Gamelib.DesignDoc

namespace Gamelib.RuleSuite
variable {K D : Type} [DecidableEq K] [Hashable K]

/-- Choose checks to rerun using the dependency closure of a version comparison.
Retain declaration order and multiplicity. Rerun the whole suite when
the dependency graph omits inputs that can affect the result. -/
def affected (suite : RuleSuite K D) (change : DesignDoc.Comparison K) : RuleSuite K D :=
  let keys := Std.HashSet.ofList (change.affected.map Prod.fst)
  ⟨suite.rules.filter fun r => keys.contains r.1⟩

theorem mem_affected (suite : RuleSuite K D) (change : DesignDoc.Comparison K)
    (r : K × Check D) :
    r ∈ (suite.affected change).rules ↔
      r ∈ suite.rules ∧ ∃ n, (r.1,n) ∈ change.affected := by
  simp [affected]

end Gamelib.RuleSuite
