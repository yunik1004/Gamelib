import Gamelib.Presentation.Representation
namespace Gamelib

structure Mount (Slot Id : Type) where
  slot : Slot
  child : Id
  deriving Repr

structure Part (Id Slot Data : Type) where
  asset : Asset Id Data
  children : List (Mount Slot Id) := []
  deriving Repr

abbrev Assembly (Id Slot Data : Type) := List (Part Id Slot Data)

inductive AssetIssue (Id Slot : Type) where
  | duplicate (id : Id)
  | occupied (parent : Id) (slot : Slot)
  | missing (parent : Id) (slot : Slot) (child : Id)
  | cycle (path : List Id)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

def findPart (id : I) := a.find? fun p => p.asset.id == id

def child (id : I) (slot : S) : Option I := do
  let p ← a.findPart id
  let m ← p.children.find? fun m => m.slot == slot
  return m.child

def resolve (root : I) (path : List S) : Option (Asset I D) := do
  let id ← path.foldlM a.child root
  let part ← a.findPart id
  return part.asset

def needs (root : I) (path : List S) (test : D → Bool) : Bool :=
  (a.resolve root path).any fun asset => test asset.content

/-- Visit shared subassemblies once. Only ancestors of the current node form a cycle. -/
private def visit (path : List I) (id : I) : Nat → List I → Except (List I) (List I)
  | 0, _ => .error (path.reverse ++ [id])
  | fuel+1, seen => do
    if seen.contains id then return seen
    if path.contains id then
      let cycle := path.takeWhile (· != id)
      throw (id :: cycle.reverse ++ [id])
    let some p := a.findPart id | return seen
    let done ← p.children.foldlM (fun acc m => visit (id::path) m.child fuel acc) seen
    return id :: done

def issues : List (AssetIssue I S) :=
  let ids := a.map (·.asset.id)
  let duplicates := (ids.eraseDups.filter (fun i => ids.count i > 1)).map AssetIssue.duplicate
  let links := a.flatMap fun p =>
    let slots := p.children.map Mount.slot
    let used := (slots.eraseDups.filter fun s => slots.count s > 1).map
      (AssetIssue.occupied p.asset.id)
    used ++ p.children.filterMap fun m =>
      if ids.contains m.child then none else some (.missing p.asset.id m.slot m.child)
  match ids.foldlM (fun seen i => a.visit [] i (ids.length+1) seen) [] with
  | .ok _ => duplicates ++ links
  | .error path => duplicates ++ links ++ [.cycle path]

end Assembly
end Gamelib

namespace Gamelib

/-- A resolved path with a globally consistent assembly and a checked payload. -/
structure Mounted {I S D : Type} [DecidableEq I] [DecidableEq S]
    (parts : Assembly I S D) (root : I) (path : List S) (rule : Check D) where
  asset : Asset I D
  valid : parts.issues = []
  resolved : parts.resolve root path = some asset
  accepted : rule.test asset.content = true

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

def mount (root : I) (path : List S) (rule : Check D) :
    Option (Mounted parts root path rule) :=
  if h : parts.issues = [] then
    match e : parts.resolve root path with
    | none => none
    | some a => if ok : rule.test a.content then some ⟨a,h,e,ok⟩ else none
  else none

theorem mount_iff (root : I) (path : List S) (rule : Check D) :
    (parts.mount root path rule).isSome ↔
      parts.issues = [] ∧ parts.needs root path rule.test := by
  unfold mount needs
  split
  · split <;> simp_all
  · simp_all

end Assembly
end Gamelib
