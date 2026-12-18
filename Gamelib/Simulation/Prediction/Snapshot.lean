import Gamelib.Simulation.Prediction.Live.Basic

/-! Replace a permanently lost input prefix with a trusted server checkpoint. -/

namespace Gamelib.System.Prediction.Live

variable {S A E : Type} {game : System S A E}

/-- The server state immediately before tick `first`. The transport must
authenticate this checkpoint and keep different matches separate. -/
structure Snapshot (S : Type) where
  first : Nat
  state : S
  deriving DecidableEq, Repr

inductive RestoreError (A : Type) where
  | stale (first : Nat)
  | replay (failure : Failure A)

/-- Discard predictions covered by the snapshot and replay only later inputs.
A checkpoint beyond the current forecast clears all provisional inputs.
Signals for skipped ticks cannot be reconstructed from the state alone. -/
def restore (p : Live game) (snap : Snapshot S) : Except (RestoreError A) (Live game) :=
  if snap.first < p.first then .error (.stale snap.first)
  else (start game snap.first snap.state (p.provisional.drop (snap.first - p.first))).mapError
    RestoreError.replay

theorem restore_ok {p q : Live game} {snap : Snapshot S} (ok : p.restore snap = .ok q) :
    p.first ≤ snap.first ∧ q.first = snap.first ∧ q.base = snap.state ∧
    q.provisional = p.provisional.drop (snap.first - p.first) ∧
    game.runFrom snap.state q.provisional = some q.forecast := by
  unfold restore at ok
  split at ok
  · contradiction
  · cases h : start game snap.first snap.state (p.provisional.drop (snap.first - p.first)) with
    | error => simp [h,Except.mapError] at ok
    | ok l =>
      simp [h,Except.mapError] at ok
      subst q
      obtain ⟨a,b,c,d⟩ := start_ok h
      exact ⟨by omega,a,b,c,c.symm ▸ d⟩

/-- Even clients with different histories, bases and horizons agree after
a snapshot that covers both forecasts. No lost input needs retransmission. -/
theorem restore_covers (p : Live game) (snap : Snapshot S)
    (covers : p.first + p.provisional.length ≤ snap.first) :
    p.restore snap = .ok ⟨snap.first,snap.state,[],⟨snap.state,[]⟩,rfl⟩ := by
  simp only [restore,ite_eq_right (show ¬ snap.first < p.first by omega),
    List.drop_eq_nil_of_le (show p.provisional.length ≤ snap.first - p.first by omega)]
  rw [show start game snap.first snap.state [] = .ok
    (⟨snap.first,snap.state,[],⟨snap.state,[]⟩,rfl⟩ : Live game) from start_self (game := game) ⟨snap.first,snap.state,[],⟨snap.state,[]⟩,rfl⟩]
  rfl

end Gamelib.System.Prediction.Live
