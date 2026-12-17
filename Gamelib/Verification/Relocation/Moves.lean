import Gamelib.Presentation.Assembly.Basic
import Gamelib.Verification.Ledger.Inventory
import Gamelib.Verification.Relocation.Path

namespace Gamelib

inductive RelocationIssue (I K T : Type) where
  | root (index : Nat) (place : MountPath I K)
  | missing (index : Nat) (place : MountPath I K)
  | occupied (index : Nat) (place : MountPath I K)
  | recursive (index : Nat) (move : Relocation I K)
  | nonempty (index : Nat) (place : MountPath I K)
  | wrongItem (index : Nat) (place : MountPath I K) (expected actual : T)
  | inventory (error : LedgerIssue (MountPath I K × T))
  deriving Repr, DecidableEq

/-- Index in the edit stream. A final placement discrepancy has no edit index. -/
def RelocationIssue.index? {I K T : Type} : RelocationIssue I K T → Option Nat
  | .root n _ | .missing n _ | .occupied n _ | .recursive n _
  | .nonempty n _ | .wrongItem n _ _ _ => some n
  | .inventory _ => none

namespace Relocation
variable {I K T : Type} [DecidableEq I] [DecidableEq K] (m : Relocation I K)

/-- Check each move against the result of the preceding move. The fixed
roster supplies the only available top-level parents. -/
def applyMove (roots : List I) (index : Nat) (items : List (MountPath I K × T)) :
    Except (RelocationIssue I K T) (List (MountPath I K × T)) :=
  let parent : MountPath I K := ⟨m.target.root,m.target.path.dropLast⟩
  let present := fun q => items.any (fun x => x.1 == q)
  if m.source.path.isEmpty then .error (.root index m.source)
  else if m.target.path.isEmpty then .error (.root index m.target)
  else if !present m.source then .error (.missing index m.source)
  else if m.source == m.target then .ok items
  else if m.source.root == m.target.root && m.source.path.isPrefixOf m.target.path then
    .error (.recursive index m)
  else if !(if parent.path.isEmpty then roots.contains parent.root else present parent) then
    .error (.missing index parent)
  else if present m.target then .error (.occupied index m.target)
  else .ok (items.map fun x => (m.rebase x.1,x.2))

def run (roots : List I) (items : List (MountPath I K × T)) :
    List (Relocation I K) → Nat → Except (RelocationIssue I K T) (List (MountPath I K × T))
  | [], _ => .ok items
  | move :: rest, index => do
    let next ← move.applyMove roots index items
    run roots next rest (index+1)

theorem applyMove_error_index {roots : List I} {index : Nat}
    {items : List (MountPath I K × T)} {issue : RelocationIssue I K T}
    (fail : m.applyMove roots index items = .error issue) : issue.index? = some index := by
  unfold applyMove at fail
  dsimp only at fail
  repeat' first | contradiction | split at fail
  all_goals cases fail; rfl

theorem applyMove_items {roots : List I} {index : Nat} {before after : List (MountPath I K × T)}
    (ok : m.applyMove roots index before = .ok after) :
    after.map Prod.snd = before.map Prod.snd := by
  unfold applyMove at ok
  dsimp only at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals simp [Function.comp_def]

theorem run_items {roots : List I} {index : Nat} {before after : List (MountPath I K × T)}
    {moves : List (Relocation I K)} (ok : run roots before moves index = .ok after) :
    after.map Prod.snd = before.map Prod.snd := by
  induction moves generalizing index before with
  | nil => simp [run] at ok; simp [ok]
  | cons move rest ih =>
    rw [run] at ok
    cases h : move.applyMove roots index before with
    | error => rw [h] at ok; contradiction
    | ok next =>
      rw [h] at ok
      have tail : run roots next rest (index+1) = .ok after := ok
      exact (ih tail).trans (move.applyMove_items h)

variable [DecidableEq T] (roots : List I) (before after : List (MountPath I K × T))
  (moves : List (Relocation I K))

/-- Preserve the first failed edit. On success compare the full placement list
with the observed result, ignoring order but keeping duplicate counts. -/
def checkResult (result : Except (RelocationIssue I K T) (List (MountPath I K × T))) :
    Option (RelocationIssue I K T) :=
  match result with
  | .error issue => some issue
  | .ok expected => (Exchange.discrepancy? expected after []).map .inventory

theorem checkResult_iff (result : Except (RelocationIssue I K T) (List (MountPath I K × T))) :
    checkResult after result = none ↔
      ∃ expected, result = .ok expected ∧ expected.Perm after := by
  unfold checkResult
  cases result with
  | error => simp
  | ok expected =>
    simp [Exchange.discrepancy_nil_iff]

def check : Option (RelocationIssue I K T) :=
  checkResult after (run roots before moves 0)

theorem check_iff :
    check roots before after moves = none ↔
      ∃ expected, run roots before moves 0 = .ok expected ∧ expected.Perm after :=
  checkResult_iff _ _

theorem check_preserves_items (clear : check roots before after moves = none) :
    (before.map Prod.snd).Perm (after.map Prod.snd) := by
  obtain ⟨expected,ok,perm⟩ := (check_iff _ _ _ _).mp clear
  rw [← run_items ok]
  exact perm.map _

end Relocation
end Gamelib
