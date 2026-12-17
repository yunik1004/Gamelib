import Gamelib.Presentation.Assembly.Index

/-! Check the root and each attachment on one path against projected asset values. -/

namespace Gamelib

/-- The root has depth zero. A missing slot has the depth of its expected child. -/
inductive ChainIssue (I S K : Type) where
  | broken (depth : Nat) (failure : PathFailure I S)
  | mismatch (depth : Nat) (expected actual : K)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D K : Type} [DecidableEq K] (parts : Assembly I S D) (idx : Index I S D)
  (project : Asset I D → K)

private def Index.checkChain (depth : Nat) (root : I) (expected : K)
    (links : List (S × K)) : Option (ChainIssue I S K) :=
  match idx.findPart root with
  | none => some (.broken depth (.missingPart root))
  | some p =>
    let actual := project p.asset
    if actual ≠ expected then some (.mismatch depth expected actual)
    else
      match links with
      | [] => none
      | (slot,value) :: rest =>
        match idx.child root slot with
        | none => some (.broken (depth + 1) (.missingSlot root slot))
        | some id => Index.checkChain (depth + 1) id value rest

variable (root : I) (expectedRoot : K) (links : List (S × K))

/-- Check a prepared index. Each link names a slot and the expected value of its child.
Stop at the first failure, even if a later slot would also fail. -/
def Index.firstChainIssue? :=
  idx.checkChain project 0 root expectedRoot links

variable [DecidableEq I] [DecidableEq S]

/-- Compare the root and each successive child in path order using first-match lookup.
Check the assembly separately for duplicate declarations, cycles and unrelated links. -/
def firstChainIssue? :=
  parts.linearIndex.firstChainIssue? project root expectedRoot links

@[simp] theorem index_firstChainIssue? [Hashable I] [Hashable S] :
    parts.index.firstChainIssue? project root expectedRoot links =
      parts.firstChainIssue? project root expectedRoot links := by
  rw [index_eq_linearIndex,firstChainIssue?]

private theorem checkChain_eq_none_iff (depth : Nat) :
    parts.linearIndex.checkChain project depth root expectedRoot links = none ↔
      (parts.lineage root (links.map Prod.fst)).map (List.map project) =
        some (expectedRoot :: links.map Prod.snd) := by
  induction links generalizing depth root expectedRoot with
  | nil =>
    cases p : parts.findPart root <;>
      simp [Index.checkChain,Index.findPart,linearIndex,lineage,p]
  | cons link rest ih =>
    obtain ⟨slot,value⟩ := link
    rw [Index.checkChain,List.map_cons,lineage]
    cases p : parts.findPart root with
    | none => simp [Index.findPart,linearIndex,p]
    | some part =>
      have lookup : parts.linearIndex.findPart root = some part := by
        simp [Index.findPart,linearIndex,p]
      rw [lookup]
      cases m : part.children.find? (fun x => x.slot == slot) with
      | none => simp [Index.child,linearIndex,p,m] <;> split <;> simp
      | some child =>
        have key : parts.linearIndex.child root slot = some child.child := by
          simp [Index.child,linearIndex,p,m]
        simp only [key]
        specialize ih child.child value (depth + 1)
        cases run : parts.lineage child.child (rest.map Prod.fst) <;> simp [run] at ih ⊢ <;> grind

theorem firstChainIssue?_eq_none_iff :
    parts.firstChainIssue? project root expectedRoot links = none ↔
      (parts.lineage root (links.map Prod.fst)).map (List.map project) =
        some (expectedRoot :: links.map Prod.snd) :=
  parts.checkChain_eq_none_iff project root expectedRoot links 0

end Assembly
end Gamelib
