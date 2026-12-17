import Gamelib.Presentation.Assembly.Basic
import Gamelib.Verification.Relocation.Path
import Gamelib.Verification.Relocation.Moves
import Gamelib.Verification.Relocation.Placement
import Gamelib.Verification.Relocation.Roster

/-! Identify the shortest prefix that reproduces a failed edit. -/

namespace Gamelib

private theorem failingPrefix {S X E : Type} (run : S → List X → Nat → Except E S)
    (pos : E → Option Nat)
    (empty : ∀ s i, run s [] i = .ok s)
    (step : ∀ s x xs i, run s (x :: xs) i =
      (run s [x] i).bind fun next => run next xs (i+1))
    (single : ∀ s x i e, run s [x] i = .error e → pos e = some i)
    {s : S} {xs : List X} {i : Nat} {e : E} (fail : run s xs i = .error e) :
    ∃ n < xs.length, pos e = some (i+n) ∧
      (∀ k ≤ n, ∃ prior, run s (xs.take k) i = .ok prior) ∧
      run s (xs.take (n+1)) i = .error e := by
  induction xs generalizing s i with
  | nil => rw [empty] at fail; contradiction
  | cons x xs ih =>
    rw [step] at fail
    cases hit : run s [x] i with
    | error err =>
      rw [hit] at fail
      have same : err = e := Except.error.inj fail
      subst err
      refine ⟨0,by simp,single s x i e hit,?_,hit⟩
      intro k le
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact ⟨s,empty s i⟩
    | ok next =>
      rw [hit] at fail
      obtain ⟨n,lt,idx,ok,bad⟩ := ih (s := next) (i := i+1) fail
      refine ⟨n+1,by simpa,by rwa [show i + (n+1) = i+1+n by omega],?_,?_⟩
      · intro k le
        cases k with
        | zero => exact ⟨s,empty s i⟩
        | succ k =>
          rw [List.take_succ_cons,step,hit]
          exact ok k (Nat.le_of_succ_le_succ le)
      · rw [List.take_succ_cons,step,hit]
        exact bad

variable {I K T : Type} [DecidableEq I] [DecidableEq K]
  {roots : List I} {items : List (MountPath I K × T)} {index : Nat}

/-- The offset excludes the supplied starting index. Including the move at
that offset reproduces the failure. -/
theorem Relocation.run_error {moves : List (Relocation I K)} {issue : RelocationIssue I K T}
    (fail : run roots items moves index = .error issue) :
    ∃ n < moves.length, issue.index? = some (index+n) ∧
      (∀ k ≤ n, ∃ prior, run roots items (moves.take k) index = .ok prior) ∧
      run roots items (moves.take (n+1)) index = .error issue := by
  apply failingPrefix (run roots) RelocationIssue.index? (fun _ _ => rfl) _ _ fail
  · intro s x xs i
    simp only [run]
    cases x.applyMove roots i s <;> rfl
  · intro s x i e bad
    simp only [run] at bad
    cases hit : x.applyMove roots i s with
    | ok => rw [hit] at bad; contradiction
    | error => rw [hit] at bad; cases bad; exact x.applyMove_error_index hit

variable [DecidableEq T]

theorem PlacementEdit.run_error {edits : List (PlacementEdit I K T)} {issue : RelocationIssue I K T}
    (fail : run roots items edits index = .error issue) :
    ∃ n < edits.length, issue.index? = some (index+n) ∧
      (∀ k ≤ n, ∃ prior, run roots items (edits.take k) index = .ok prior) ∧
      run roots items (edits.take (n+1)) index = .error issue := by
  apply failingPrefix (run roots) RelocationIssue.index? (fun _ _ => rfl) _ _ fail
  · intro s x xs i
    simp only [run]
    cases applyEdit roots s i x <;> rfl
  · intro s x i e bad
    simp only [run] at bad
    cases hit : applyEdit roots s i x with
    | ok => rw [hit] at bad; contradiction
    | error => rw [hit] at bad; cases bad; exact applyEdit_error_index hit

theorem RosterEdit.run_error {edits : List (RosterEdit I K T)} {issue : RosterIssue I K T}
    (fail : run roots items edits index = .error issue) :
    ∃ n < edits.length, issue.index? = some (index+n) ∧
      (∀ k ≤ n, ∃ prior, run roots items (edits.take k) index = .ok prior) ∧
      run roots items (edits.take (n+1)) index = .error issue := by
  apply failingPrefix (fun s : List I × List (MountPath I K × T) => run s.1 s.2)
    RosterIssue.index? (fun _ _ => rfl) _ _ (s := (roots,items)) fail
  · intro s x xs i
    cases x <;> simp only [run] <;> split <;> try rfl
    split <;> rfl
  · intro s x i e bad
    cases x with
    | join | leave =>
      simp only [run] at bad
      repeat' first | contradiction | split at bad
      all_goals cases bad; rfl
    | equipment edit =>
      simp only [run] at bad
      split at bad
      · rename_i hit
        cases bad
        exact PlacementEdit.applyEdit_error_index hit
      · contradiction

variable {after : List (MountPath I K × T)}

private theorem indexedResult {result : Except (RelocationIssue I K T) (List (MountPath I K × T))}
    {issue : RelocationIssue I K T}
    (hit : Relocation.checkResult after result = some issue)
    (indexed : result = .error issue → issue.index?.isSome) :
    issue.index?.isSome ↔ result = .error issue := by
  refine ⟨fun h => ?_,indexed⟩
  cases result with
  | error => simpa [Relocation.checkResult] using hit
  | ok expected =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    contradiction

theorem Relocation.check_index_iff {moves : List (Relocation I K)} {issue : RelocationIssue I K T}
    (hit : check roots items after moves = some issue) :
    issue.index?.isSome ↔ run roots items moves 0 = .error issue := by
  apply indexedResult (after := after) hit
  intro bad
  obtain ⟨_,_,eq,_⟩ := run_error bad
  simp [eq]

theorem PlacementEdit.check_index_iff {edits : List (PlacementEdit I K T)}
    {issue : RelocationIssue I K T} (hit : check roots items after edits = some issue) :
    issue.index?.isSome ↔ run roots items edits 0 = .error issue := by
  apply indexedResult (after := after) hit
  intro bad
  obtain ⟨_,_,eq,_⟩ := run_error bad
  simp [eq]

theorem RosterEdit.check_index_iff {final : List I} {edits : List (RosterEdit I K T)}
    {issue : RosterIssue I K T} (hit : check roots final items after edits = some issue) :
    issue.index?.isSome ↔ run roots.eraseDups items edits 0 = .error issue := by
  constructor
  · intro indexed
    unfold check at hit
    cases h : run roots.eraseDups items edits 0 with
    | error => simpa [h] using hit
    | ok pair =>
      obtain ⟨expected,placements⟩ := pair
      rw [h] at hit
      dsimp only at hit
      split at hit
      · cases hit; contradiction
      · simp only [Relocation.checkResult,Option.map_map,Option.map_eq_some_iff] at hit
        obtain ⟨_,_,rfl⟩ := hit
        contradiction
  · intro bad
    obtain ⟨_,_,eq,_⟩ := run_error bad
    simp [eq]

end Gamelib
