import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.ReplayAudit.Delta
import Gamelib.Verification.ReplayAudit.Timeline

/-! Audit changes in snapshot diagnostics across accepted inputs. -/

namespace Gamelib

namespace ReplayAudit
variable {S A E D : Type} [DecidableEq D] (issues : S → List D) (game : System S A E)

/-- Compare consecutive snapshots. Opening issues establish the baseline.
Use `timeline` to see both increases and decreases along a recording. -/
def changes : ReplayAudit S A E (IssueDelta D) where
  step s _ out := IssueDelta.report (issues s) (issues out.state)

/-- Search only increases. A recurring issue counts again after its removal.
An unchanged opening issue cannot mask a later increase. -/
def regressions : ReplayAudit S A E (List D) where
  step s _ out := batch (IssueDelta.between (issues s) (issues out.state)).added

theorem changes_valid :
    (changes issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ d, (issues s).count d = (issues out.state).count d := by
  simp [Valid,changes,IssueDelta.report_none]

theorem regressions_valid :
    (regressions issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ d, (issues out.state).count d ≤ (issues s).count d := by
  simp [Valid,regressions,batch_none,IssueDelta.added_nil]

/-- A valid regression audit bounds every reachable count by its opening value. -/
theorem regressions_bound (valid : (regressions issues).Valid game)
    {s : S} (seen : game.Reachable s) (d : D) :
    (issues s).count d ≤ (issues game.initial).count d := by
  induction seen with
  | start => exact Nat.le_refl _
  | next prev step ih =>
    exact Nat.le_trans ((regressions_valid issues game).mp valid _ prev _ _ step d) ih

/-- A timeline entry identifies the accepted step and the exact changes in
its two snapshots. Unchanged counts never produce an entry. -/
theorem changes_timeline_iff (path : List A) (n : Nat) (s : S) (a : A) (t : S)
    (es : List E) (delta : IssueDelta D) :
    .failed n s a t es delta ∈ (changes issues).timeline game path ↔
      (∃ prior rest signals, path = prior ++ a :: rest ∧ n = prior.length ∧
        game.replay prior = some ⟨s,signals⟩) ∧
      game.step s a = some ⟨t,es⟩ ∧
      delta = IssueDelta.between (issues s) (issues t) ∧
      ∃ d, (issues s).count d ≠ (issues t).count d := by
  rw [timeline_failed_iff]
  simp only [changes,IssueDelta.report,IssueDelta.toOption]
  split
  · rename_i empty
    simp [IssueDelta.added_nil,IssueDelta.removed_nil] at empty
    have eq := fun d => Nat.le_antisymm (empty.2 d) (empty.1 d)
    simp [eq]
  · rename_i diff
    have someDiff : ∃ d, (issues s).count d ≠ (issues t).count d := by
      apply Classical.byContradiction
      intro same
      simp at same
      exact diff (by simp [IssueDelta.added_nil,IssueDelta.removed_nil,same])
    simp only [someDiff,and_true,Option.some.injEq]
    grind

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- A shortest regression replay ends on a strict count increase. -/
theorem regressions_last {actions path : List A} {limit : Nat}
    (found : (regressions issues).findIssue game actions limit = .found path) :
    ∃ setup a before out, path = setup ++ [a] ∧ game.replay setup = some before ∧
      game.step before.state a = some out ∧
      (regressions issues).diagnose game path =
        some (IssueDelta.between (issues before.state) (issues out.state)).added ∧
      ∃ d, (issues before.state).count d < (issues out.state).count d := by
  rcases (regressions issues).findIssue_last game found with opening |
    ⟨setup,a,before,out,ds,eq,run,step,hit,diag⟩
  · simp [regressions] at opening
  simp [regressions,batch,IssueDelta.added_nil] at hit
  obtain ⟨increase,rfl⟩ := hit
  exact ⟨setup,a,before,out,eq,run,step,diag,increase⟩

/-- Within the certified depth, no listed accepted step can increase a count.
The bound includes the final action. -/
theorem regressions_clear_after {actions path : List A} {limit : Nat}
    (bound : ((regressions issues).findIssue game actions limit).ExcludesThrough limit
      (path.length + 1))
    (allowed : ∀ b ∈ path, b ∈ actions) {before : Change S E} (run : game.replay path = some before)
    {a : A} (listed : a ∈ actions) {out : Change S E} (step : game.step before.state a = some out)
    (d : D) :
    (issues out.state).count d ≤ (issues before.state).count d := by
  have ok := game.findInputIssue_clear_after (regressions issues).issue bound allowed run listed
  simp [issue,step,regressions,batch_none,IssueDelta.added_nil] at ok
  exact ok d

end ReplayAudit
end Gamelib
namespace Gamelib.ReplayAudit
variable {S A E D K : Type} [DecidableEq K] (key : D → K) (issues : S → List D)
  (game : System S A E)

/-- Compare consecutive snapshots by key and report the original unmatched
records. A change to a field outside the key alone produces no report. -/
def changesBy : ReplayAudit S A E (IssueDelta D) where
  step s _ out := (IssueDelta.betweenBy key (issues s) (issues out.state)).toOption

/-- Return destination records for keys whose counts increased. -/
def regressionsBy : ReplayAudit S A E (List D) where
  step s _ out := batch (IssueDelta.addedBy key (issues s) (issues out.state))

theorem regressionsBy_step (s : S) (a : A) (out : Change S E) (ds : List D) :
    (regressionsBy key issues).step s a out = some ds ↔
      ds = (IssueDelta.betweenBy key (issues s) (issues out.state)).added ∧ ds ≠ [] := by
  change batch (IssueDelta.betweenBy key (issues s) (issues out.state)).added = some ds ↔ _
  cases (IssueDelta.betweenBy key (issues s) (issues out.state)).added <;>
    simp [batch,eq_comm] <;> grind

theorem changesBy_pass (s : S) (a : A) (out : Change S E) :
    (changesBy key issues).step s a out = none ↔
      (changes (fun t => (issues t).map key)).step s a out = none := by
  simp [changesBy,changes,IssueDelta.report,IssueDelta.toOption,IssueDelta.betweenBy_added_nil,
    IssueDelta.betweenBy_removed_nil,IssueDelta.added_nil,IssueDelta.removed_nil]

theorem regressionsBy_pass (s : S) (a : A) (out : Change S E) :
    (regressionsBy key issues).step s a out = none ↔
      (regressions (fun t => (issues t).map key)).step s a out = none := by
  change batch (IssueDelta.betweenBy key (issues s) (issues out.state)).added = none ↔ _
  simp [batch_none,IssueDelta.betweenBy_added_nil,regressions,IssueDelta.added_nil]

theorem changesBy_valid :
    (changesBy key issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ k, ((issues s).map key).count k = ((issues out.state).map key).count k := by
  rw [← changes_valid (fun t => (issues t).map key) game]
  simp only [Valid,changesBy_pass]
  simp [changesBy,changes]

theorem regressionsBy_valid :
    (regressionsBy key issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ k, ((issues out.state).map key).count k ≤ ((issues s).map key).count k := by
  rw [← regressions_valid (fun t => (issues t).map key) game]
  simp only [Valid,regressionsBy_pass]
  simp [regressionsBy,regressions]

/-- Identity keys preserve full diagnostic records, including duplicates. -/
theorem changesBy_id [DecidableEq D] :
    changesBy (A := A) (E := E) id issues = changes issues := by
  simp [changesBy,changes,IssueDelta.report,IssueDelta.betweenBy_id]

theorem regressionsBy_id [DecidableEq D] :
    regressionsBy (A := A) (E := E) id issues = regressions issues := by
  simp [regressionsBy,regressions,IssueDelta.addedBy_eq,IssueDelta.betweenBy_id]

variable [DecidableEq S] [Hashable S] [DecidableEq A]

theorem changesBy_findIssue (actions : List A) (limit : Nat) :
    (changesBy key issues).findIssue game actions limit =
      (changes (fun s => (issues s).map key)).findIssue game actions limit :=
  findIssue_congr game _ _ (iff_of_true rfl rfl) (fun s a out _ => changesBy_pass key issues s a out) actions limit

theorem regressionsBy_findIssue (actions : List A) (limit : Nat) :
    (regressionsBy key issues).findIssue game actions limit =
      (regressions (fun s => (issues s).map key)).findIssue game actions limit :=
  findIssue_congr game _ _ (iff_of_true rfl rfl) (fun s a out _ => regressionsBy_pass key issues s a out) actions limit

end Gamelib.ReplayAudit

namespace Gamelib.ReplayAudit
variable {S A E D K : Type} [DecidableEq K] [Hashable K] (key : D → K) (issues : S → List D)

/-- Compare large snapshots using a count index for each side. -/
def indexedChangesBy : ReplayAudit S A E (IssueDelta D) where
  step s _ out := (IssueDelta.indexedBy key (issues s) (issues out.state)).toOption

/-- Index only the source snapshot when searching for increases. -/
def indexedRegressionsBy : ReplayAudit S A E (List D) where
  step s _ out := batch (IssueDelta.indexedAddedBy key (issues s) (issues out.state))

theorem indexedChangesBy_eq :
    indexedChangesBy (A := A) (E := E) key issues = changesBy key issues := by
  simp [indexedChangesBy,changesBy,IssueDelta.indexedBy_eq]

theorem indexedRegressionsBy_eq :
    indexedRegressionsBy (A := A) (E := E) key issues = regressionsBy key issues := by
  simp [indexedRegressionsBy,regressionsBy,IssueDelta.indexedAddedBy_eq]

end Gamelib.ReplayAudit
