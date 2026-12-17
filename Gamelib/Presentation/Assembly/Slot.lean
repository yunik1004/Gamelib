import Gamelib.Presentation.Assembly.Index

/-! Read one optional attachment without treating a broken parent path as an empty slot. -/

namespace Gamelib.Assembly

variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (parent : MountPath I S) (slot : S)

/-- Walk to the parent using a prepared index. Only the final slot may be absent. -/
def Index.readSlot (idx : Index I S D) (parent : MountPath I S) (slot : S) :
    Except (PathFailure I S) (Option (Asset I D)) :=
  match idx.foldPath (fun _ _ => ()) () parent.root parent.path with
  | .error e => .error e
  | .ok (_,p) =>
    match idx.child p.asset.id slot with
    | none => .ok none
    | some id =>
      match idx.findPart id with
      | none => .error (.missingPart id)
      | some child => .ok (some child.asset)

/-- Return the first mounted asset or none for an empty slot on a resolved parent.
Report the first path failure or the missing child ID for a dangling link.
This lookup does not validate other slots or reject duplicate entries. -/
def readSlot : Except (PathFailure I S) (Option (Asset I D)) :=
  parts.linearIndex.readSlot parent slot

@[simp] theorem index_readSlot [Hashable I] [Hashable S] :
    parts.index.readSlot parent slot = parts.readSlot parent slot := by
  rw [index_eq_linearIndex,readSlot]

theorem readSlot_parent_error {e : PathFailure I S}
    (failed : parts.inspectChain parent.root parent.path = .error e) :
    parts.readSlot parent slot = .error e := by
  rw [parts.inspectChain_error_iff (fun _ _ => ()) (),foldPath] at failed
  rw [readSlot,Index.readSlot,failed]

private theorem readSlot_resolved {p : Asset I D}
    (hit : parts.resolve parent.root parent.path = some p) :
    parts.readSlot parent slot =
      match parts.child p.id slot with
      | none => .ok none
      | some id =>
        match parts.findPart id with
        | none => .error (.missingPart id)
        | some child => .ok (some child.asset) := by
  rw [← parts.foldPath_resolve (fun _ _ => ()) (),foldPath] at hit
  rw [readSlot,Index.readSlot]
  cases eq : parts.linearIndex.foldPath (fun _ _ => ()) () parent.root parent.path with
  | error e => simp [eq,Except.toOption] at hit
  | ok pair =>
    simp [eq,Except.toOption] at hit
    subst p
    have c : parts.linearIndex.child pair.2.asset.id slot = parts.child pair.2.asset.id slot := by
      simp only [Index.child,linearIndex,child]
      cases parts.findPart pair.2.asset.id <;> rfl
    simp only [c]
    simp [Index.findPart,linearIndex,Function.comp_def]

theorem readSlot_dangling {p : Asset I D} {id : I}
    (hit : parts.resolve parent.root parent.path = some p)
    (link : parts.child p.id slot = some id) (missing : parts.findPart id = none) :
    parts.readSlot parent slot = .error (.missingPart id) := by
  rw [parts.readSlot_resolved parent slot hit,link]
  simp [missing]

private theorem failed_parent (miss : parts.resolve parent.root parent.path = none) :
    (∃ e, parts.readSlot parent slot = .error e) ∧
      parts.resolve parent.root (parent.path ++ [slot]) = none := by
  constructor
  · rw [← parts.foldPath_resolve (fun _ _ => ()) (),foldPath] at miss
    rw [readSlot,Index.readSlot]
    cases eq : parts.linearIndex.foldPath (fun _ _ => ()) () parent.root parent.path <;>
      simp_all [Except.toOption]
  · unfold resolve at *
    rw [List.foldlM_append]
    cases eq : parent.path.foldlM parts.child parent.root with
    | none => rfl
    | some id =>
      have no : parts.findPart id = none := by
        cases h : parts.findPart id <;> simp_all
      simp [child,no]

theorem readSlot_some_iff (asset : Asset I D) :
    parts.readSlot parent slot = .ok (some asset) ↔
      parts.resolve parent.root (parent.path ++ [slot]) = some asset := by
  cases hit : parts.resolve parent.root parent.path with
  | none =>
    obtain ⟨⟨_,e⟩,absent⟩ := parts.failed_parent parent slot hit
    simp [e,absent]
  | some p =>
    rw [parts.readSlot_resolved parent slot hit,parts.resolve_append hit]
    cases c : parts.child p.id slot with
    | none => simp [resolve,c]
    | some id => cases h : parts.findPart id <;> simp [resolve,c,h]

theorem readSlot_none_iff :
    parts.readSlot parent slot = .ok none ↔
      ∃ p, parts.resolve parent.root parent.path = some p ∧ parts.child p.id slot = none := by
  cases hit : parts.resolve parent.root parent.path with
  | none =>
    obtain ⟨_,e⟩ := (parts.failed_parent parent slot hit).1
    simp [e]
  | some p =>
    rw [parts.readSlot_resolved parent slot hit]
    cases c : parts.child p.id slot with
    | none => simp [c]
    | some id => cases h : parts.findPart id <;> simp [c,h]

end Gamelib.Assembly
