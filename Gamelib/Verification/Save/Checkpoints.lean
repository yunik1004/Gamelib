import Gamelib.Simulation.StateAudit
import Gamelib.Verification.Save.Restore

/-! Test a save at each permitted checkpoint without altering subsequent gameplay. -/

namespace Gamelib.SaveCodec
variable {S D A E I : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool) (check : S → S → Option I)

/-- Inspect the initial state and each state after an accepted action. Skip states
where saves are disabled. Stop at the first failed restoration or rejected input.
Continue gameplay from the original state after each successful check. -/
def firstRestoreIssue? (actions : List A) :
    Option (System.StateIssue S A (RestoreIssue S D I)) :=
  game.firstStateIssue? (fun s => if canSave s then codec.checkRestore check s else none) actions

theorem firstRestoreIssue?_eq_none (actions : List A) :
    codec.firstRestoreIssue? game canSave check actions = none ↔
      ∀ pre, pre <+: actions → ∃ s, game.endpoint game.initial pre = some s ∧
        (canSave s → ∃ t, codec.decode (codec.encode s) = some t ∧ check s t = none) := by
  simp [firstRestoreIssue?,System.firstStateIssue?_eq_none,checkRestore_eq_none_iff]

/-- Checking every successful recording covers exactly the reachable save points.
Rejected inputs still fail an individual recording check. -/
theorem restores_iff_firstRestoreIssue :
    codec.Restores game canSave check ↔
      ∀ actions out, game.replay actions = some out →
        codec.firstRestoreIssue? game canSave check actions = none := by
  constructor
  · intro ok actions out run
    apply (codec.firstRestoreIssue?_eq_none game canSave check actions).mpr
    rintro pre ⟨rest,rfl⟩
    rw [System.replay,System.run_append] at run
    cases hit : game.runFrom game.initial pre with
    | none => simp [hit] at run
    | some c =>
      refine ⟨c.state,by rw [System.endpoint_eq,hit]; rfl,fun allowed => ?_⟩
      exact (codec.checkRestore_eq_none_iff check c.state).mp
        (ok c.state (game.run_reachable .start hit) allowed)
  · intro ok s reach allowed
    obtain ⟨path,signals,run⟩ := (game.reachable_iff_replay s).mp reach
    obtain ⟨t,hit,valid⟩ :=
      (codec.firstRestoreIssue?_eq_none game canSave check path).mp (ok _ _ run) path (by simp)
    rw [System.endpoint_eq,← System.replay,run] at hit
    cases hit
    exact (codec.checkRestore_eq_none_iff check s).mpr (valid allowed)

end Gamelib.SaveCodec
