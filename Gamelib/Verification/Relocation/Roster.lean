import Gamelib.Presentation.Assembly.Basic
import Gamelib.Verification.Ledger.Inventory
import Gamelib.Verification.Relocation.Moves
import Gamelib.Verification.Relocation.Placement

namespace Gamelib

/-- Owners enter and leave empty. Record equipment changes in the same stream. -/
inductive RosterEdit (I K T : Type) where
  | join (owner : I)
  | leave (owner : I)
  | equipment (edit : PlacementEdit I K T)
  deriving Repr, DecidableEq

inductive RosterIssue (I K T : Type) where
  | alreadyPresent (index : Nat) (owner : I)
  | absent (index : Nat) (owner : I)
  | stillEquipped (index : Nat) (place : MountPath I K)
  | equipment (issue : RelocationIssue I K T)
  | membership (issue : LedgerIssue I)
  deriving Repr, DecidableEq

/-- Count joins, departures and equipment edits together. Final roster and
placement discrepancies have no edit index. -/
def RosterIssue.index? {I K T : Type} : RosterIssue I K T → Option Nat
  | .alreadyPresent n _ | .absent n _ | .stillEquipped n _ => some n
  | .equipment issue => issue.index?
  | .membership _ => none

namespace RosterEdit
variable {I K T : Type}

def granted : RosterEdit I K T → Option T
  | .equipment edit => edit.granted
  | _ => none

def consumed : RosterEdit I K T → Option T
  | .equipment edit => edit.consumed
  | _ => none

variable [DecidableEq I] [DecidableEq K] [DecidableEq T]

/-- Start with distinct owners and complete placements. Indices count all
edits in the input, including joins and departures. -/
def run (owners : List I) (items : List (MountPath I K × T)) :
    List (RosterEdit I K T) → Nat →
    Except (RosterIssue I K T) (List I × List (MountPath I K × T))
  | [], _ => .ok (owners,items)
  | .join i :: rest, n =>
    if i ∈ owners then .error (.alreadyPresent n i)
    else run (i :: owners) items rest (n+1)
  | .leave i :: rest, n =>
    if i ∉ owners then .error (.absent n i)
    else match items.find? (fun x => x.1.root == i) with
      | some (q,_) => .error (.stillEquipped n q)
      | none => run (owners.erase i) items rest (n+1)
  | .equipment e :: rest, n =>
    match PlacementEdit.applyEdit owners items n e with
    | .error issue => .error (.equipment issue)
    | .ok next => run owners next rest (n+1)

theorem run_balance {owners final : List I} {items after : List (MountPath I K × T)}
    {edits : List (RosterEdit I K T)} {index : Nat}
    (ok : run owners items edits index = .ok (final,after)) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  induction edits generalizing owners items index with
  | nil => simp [run] at ok; simp [ok.2]
  | cons e rest ih =>
    cases e with
    | join i =>
      rw [run] at ok
      split at ok
      · contradiction
      simpa [List.filterMap_cons,consumed,granted] using ih ok
    | leave i =>
      rw [run] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      simpa [List.filterMap_cons,consumed,granted] using ih ok
    | equipment edit =>
      rw [run] at ok
      split at ok
      · contradiction
      rename_i next h
      have tail := ih ok
      have one := PlacementEdit.applyEdit_balance h k
      cases edit <;> simp [List.filterMap_cons,granted,consumed,PlacementEdit.granted,
        PlacementEdit.consumed,List.count_cons] at one ⊢ <;> omega

def joined : RosterEdit I K T → Option I
  | .join i => some i
  | _ => none

def departed : RosterEdit I K T → Option I
  | .leave i => some i
  | _ => none

theorem run_members {owners final : List I} {items after : List (MountPath I K × T)}
    {edits : List (RosterEdit I K T)} {index : Nat}
    (ok : run owners items edits index = .ok (final,after)) (i : I) :
    final.count i + (edits.filterMap departed).count i =
      owners.count i + (edits.filterMap joined).count i := by
  induction edits generalizing owners items index with
  | nil => simp [run] at ok; simp [ok.1]
  | cons e rest ih =>
    cases e with
    | join j =>
      rw [run] at ok
      split at ok
      · contradiction
      have tail := ih ok
      simp [List.filterMap_cons,joined,departed,List.count_cons] at tail ⊢
      omega
    | leave j =>
      rw [run] at ok
      split at ok
      · contradiction
      rename_i present
      have eq := (List.perm_cons_erase (Decidable.of_not_not present)).count_eq i
      split at ok
      · contradiction
      have tail := ih ok
      simp [List.filterMap_cons,joined,departed,List.count_cons] at eq ⊢
      omega
    | equipment edit =>
      rw [run] at ok
      split at ok
      · contradiction
      simpa [List.filterMap_cons,joined,departed] using ih ok

variable (owners final : List I) (items after : List (MountPath I K × T))
  (edits : List (RosterEdit I K T))

/-- Compare both membership and equipment, ignoring order and duplicate roster IDs. -/
def check : Option (RosterIssue I K T) :=
  match run owners.eraseDups items edits 0 with
  | .error issue => some issue
  | .ok (expected,placements) =>
    match Exchange.discrepancy? expected final.eraseDups [] with
    | some issue => some (.membership issue)
    | none => (Relocation.checkResult after (.ok placements)).map .equipment

theorem check_iff :
    check owners final items after edits = none ↔
      ∃ expected placements, run owners.eraseDups items edits 0 = .ok (expected,placements) ∧
        expected.Perm final.eraseDups ∧ placements.Perm after := by
  unfold check
  cases run owners.eraseDups items edits 0 with
  | error => simp
  | ok pair =>
    obtain ⟨expected,placements⟩ := pair
    cases h : Exchange.discrepancy? expected final.eraseDups [] <;>
      simp [← Exchange.discrepancy_nil_iff,h,Relocation.checkResult_iff,and_assoc]

theorem check_balance (clear : check owners final items after edits = none) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  obtain ⟨_,_,ok,_,perm⟩ := (check_iff _ _ _ _ _).mp clear
  rw [← (perm.map Prod.snd).count_eq k]
  exact run_balance ok k

theorem check_members (clear : check owners final items after edits = none) (i : I) :
    final.eraseDups.count i + (edits.filterMap departed).count i =
      owners.eraseDups.count i + (edits.filterMap joined).count i := by
  obtain ⟨_,_,ok,perm,_⟩ := (check_iff _ _ _ _ _).mp clear
  rw [← perm.count_eq i]
  exact run_members ok i

end RosterEdit
end Gamelib
