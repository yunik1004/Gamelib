import Gamelib.Presentation.Assembly.Basic
import Gamelib.Verification.Relocation.Path
import Gamelib.Verification.Relocation.Moves

namespace Gamelib

/-- One ordered edit to a complete list of attachments. -/
inductive PlacementEdit (I K T : Type) where
  | move (change : Relocation I K)
  | grant (place : MountPath I K) (item : T)
  | consume (place : MountPath I K) (item : T)
  deriving Repr, DecidableEq

namespace PlacementEdit
variable {I K T : Type}

def granted : PlacementEdit I K T → Option T
  | .grant _ k => some k
  | _ => none

def consumed : PlacementEdit I K T → Option T
  | .consume _ k => some k
  | _ => none

variable [DecidableEq I] [DecidableEq K] [DecidableEq T]
  (roots : List I) (items : List (MountPath I K × T))

/-- Grant into a vacant slot. Consume only the named item at a leaf.
Move or consume a container's contents before consuming the container. -/
def applyEdit (index : Nat) : PlacementEdit I K T →
    Except (RelocationIssue I K T) (List (MountPath I K × T))
  | .move m => m.applyMove roots index items
  | .grant q k =>
    let parent : MountPath I K := ⟨q.root,q.path.dropLast⟩
    let present := fun p => items.any (fun x => x.1 == p)
    if q.path.isEmpty then .error (.root index q)
    else if !(if parent.path.isEmpty then roots.contains parent.root else present parent) then
      .error (.missing index parent)
    else if present q then .error (.occupied index q)
    else .ok ((q,k) :: items)
  | .consume q k =>
    if q.path.isEmpty then .error (.root index q)
    else if (q,k) ∈ items then
      if items.any (fun x => x.1.root == q.root && q.path.isPrefixOf x.1.path && x.1 != q) then
        .error (.nonempty index q)
      else .ok (items.erase (q,k))
    else match items.find? (fun x => x.1 == q) with
      | none => .error (.missing index q)
      | some (_,actual) => .error (.wrongItem index q k actual)

def run (roots : List I) (items : List (MountPath I K × T)) : List (PlacementEdit I K T) → Nat →
    Except (RelocationIssue I K T) (List (MountPath I K × T))
  | [], _ => .ok items
  | edit :: rest, index => do
    let next ← applyEdit roots items index edit
    run roots next rest (index+1)

variable {roots items} {after : List (MountPath I K × T)} {index : Nat}

theorem applyEdit_error_index {edit : PlacementEdit I K T} {issue : RelocationIssue I K T}
    (fail : applyEdit roots items index edit = .error issue) : issue.index? = some index := by
  cases edit with
  | move m => exact m.applyMove_error_index fail
  | grant | consume =>
    simp only [applyEdit] at fail
    repeat' first | contradiction | split at fail
    all_goals cases fail; rfl

theorem applyEdit_balance {edit : PlacementEdit I K T}
    (ok : applyEdit roots items index edit = .ok after) (k : T) :
    (after.map Prod.snd).count k + (edit.consumed.toList.count k) =
      (items.map Prod.snd).count k + (edit.granted.toList.count k) := by
  cases edit with
  | move m => simp [consumed,granted,m.applyMove_items (by exact ok :
      m.applyMove roots index items = .ok after)]
  | grant q t =>
    rw [applyEdit] at ok
    dsimp only at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok; simp [consumed,granted,List.count_cons]
  | consume q t =>
    rw [applyEdit] at ok
    split at ok
    · contradiction
    split at ok
    · rename_i mem
      split at ok
      · contradiction
      cases ok
      have eq := ((List.perm_cons_erase mem).map Prod.snd).count_eq k
      simpa [consumed,granted,List.count_cons] using eq.symm
    · split at ok <;> contradiction

theorem run_balance {edits : List (PlacementEdit I K T)}
    (ok : run roots items edits index = .ok after) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  induction edits generalizing index items with
  | nil => simp [run] at ok; simp [ok]
  | cons e rest ih =>
    rw [run] at ok
    cases h : applyEdit roots items index e with
    | error => rw [h] at ok; contradiction
    | ok next =>
      rw [h] at ok
      have tail := ih (index := index+1) (items := next) ok
      have one := applyEdit_balance h k
      cases e <;> simp [List.filterMap_cons,granted,consumed,List.count_cons] at one ⊢ <;> omega

theorem run_moves (roots : List I) (items : List (MountPath I K × T))
    (moves : List (Relocation I K)) (index : Nat) :
    run roots items (moves.map move) index = Relocation.run roots items moves index := by
  induction moves generalizing index items with
  | nil => rfl
  | cons m tail ih =>
    rw [List.map_cons,run,Relocation.run,applyEdit]
    cases m.applyMove roots index items with
    | error => rfl
    | ok next => exact ih next (index+1)

variable (roots items after) (edits : List (PlacementEdit I K T))

def check : Option (RelocationIssue I K T) :=
  Relocation.checkResult after (run roots items edits 0)

theorem check_iff :
    check roots items after edits = none ↔
      ∃ expected, run roots items edits 0 = .ok expected ∧ expected.Perm after :=
  Relocation.checkResult_iff _ _

theorem check_balance (clear : check roots items after edits = none) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  obtain ⟨expected,ok,perm⟩ := (check_iff _ _ _ _).mp clear
  rw [← (perm.map Prod.snd).count_eq k]
  exact run_balance ok k

end PlacementEdit
end Gamelib
