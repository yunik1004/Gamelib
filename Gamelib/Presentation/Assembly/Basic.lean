import Gamelib.Presentation.Representation.Basic

/-! Resolve slot paths by first match and update asset content without changing links. -/

namespace Gamelib

structure Mount (Slot Id : Type) where
  slot : Slot
  child : Id
  deriving Repr, DecidableEq

structure Part (Id Slot Data : Type) where
  asset : Asset Id Data
  children : List (Mount Slot Id) := []
  deriving Repr, DecidableEq

abbrev Assembly (Id Slot Data : Type) := List (Part Id Slot Data)

inductive AssetIssue (Id Slot : Type) where
  | duplicate (id : Id)
  | occupied (parent : Id) (slot : Slot)
  | missing (parent : Id) (slot : Slot) (child : Id)
  | cycle (path : List Id)
  deriving Repr, DecidableEq

inductive PathFailure (I S : Type) where
  | missingPart (id : I)
  | missingSlot (parent : I) (slot : S)
  deriving DecidableEq, Repr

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

theorem resolved_id {root : I} {path : List S} {asset : Asset I D}
    (hit : a.resolve root path = some asset) :
    path.foldlM a.child root = some asset.id := by
  unfold resolve at hit
  cases h : path.foldlM a.child root with
  | none => simp [h] at hit
  | some id =>
    cases hp : a.findPart id with
    | none => simp [h,hp] at hit
    | some part =>
      have eq : part.asset.id = id := by simpa using List.find?_some hp
      simp [h,hp] at hit
      rw [← hit,eq]

/-- Continue from a resolved asset without walking its original path again. -/
theorem resolve_append {root : I} {path : List S} {asset : Asset I D}
    (hit : a.resolve root path = some asset) (tail : List S) :
    a.resolve root (path ++ tail) = a.resolve asset.id tail := by
  unfold resolve
  rw [List.foldlM_append,a.resolved_id hit]
  rfl

def needs (root : I) (path : List S) (test : D → Bool) : Bool :=
  (a.resolve root path).any fun asset => test asset.content

variable (edit : I → D → D)

/-- Update payloads by asset ID. Keep identifiers, intent, links and part order. -/
def mapContent : Assembly I S D :=
  a.map fun p => {p with asset := {p.asset with content := edit p.asset.id p.asset.content}}

omit [DecidableEq I] [DecidableEq S] in
@[simp] theorem mapContent_id : a.mapContent (fun _ d => d) = a := by
  simp [mapContent]

omit [DecidableEq I] [DecidableEq S] in
theorem mapContent_mapContent (next : I → D → D) :
    (a.mapContent edit).mapContent next = a.mapContent (fun i d => next i (edit i d)) := by
  simp only [mapContent,List.map_map,Function.comp_def]

omit [DecidableEq S] in
theorem findPart_mapContent (id : I) :
    (a.mapContent edit).findPart id = (a.findPart id).map fun p =>
      {p with asset := {p.asset with content := edit p.asset.id p.asset.content}} := by
  rw [mapContent,findPart,List.find?_map]
  rfl

theorem child_mapContent : (a.mapContent edit).child = a.child := by
  funext id slot
  unfold child
  rw [findPart_mapContent]
  cases a.findPart id <;> rfl

theorem resolve_mapContent (root : I) (path : List S) :
    (a.mapContent edit).resolve root path = (a.resolve root path).map fun x =>
      {x with content := edit x.id x.content} := by
  unfold resolve
  rw [child_mapContent]
  cases path.foldlM a.child root with
  | none => rfl
  | some i =>
    simp only [bind,Option.bind,findPart_mapContent]
    cases a.findPart i <;> rfl


end Assembly

structure MountPath (I S : Type) where
  root : I
  path : List S
  deriving DecidableEq, Repr, Hashable

end Gamelib
