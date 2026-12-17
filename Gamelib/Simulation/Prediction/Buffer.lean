import Gamelib.Simulation.Prediction.Journal

/-! Append inputs to a forecast between corrections or confirmations. Keep the
new segment in reverse order until the caller needs a chronological window. -/

namespace Gamelib.System.Prediction

variable {S A E : Type} {game : System S A E}

/-- An accepted extension of one specific live forecast. The origin fixes the
checkpoint and pending prefix. Read `state` and `nextTick` without rebuilding lists. -/
structure Buffer (origin : Live game) where
  private mk ::
  state : S
  nextTick : Nat
  private actions : List A
  private events : List E
  private boundary : nextTick = origin.first + origin.provisional.length + actions.length
  private simulated : game.runFrom origin.forecast.state actions.reverse =
    some ⟨state, events.reverse⟩

/-- Start at the forecast state. Count the existing pending inputs once to
locate the next absolute tick. -/
def Live.buffer (origin : Live game) : Buffer origin :=
  ⟨origin.forecast.state, origin.first + origin.provisional.length, [], [], rfl, rfl⟩

namespace Buffer

variable {origin : Live game} (b : Buffer origin)

/-- Submit a batch in order. Only new inputs run. A failure identifies the
first rejected input at its absolute tick and leaves the original buffer usable. -/
def extend (extra : List A) : Except (Failure A) (Buffer origin) :=
  if extra.isEmpty then .ok b else
    match h : simulateFrom game b.state 0 extra with
    | .ok out => .ok ⟨out.state, b.nextTick + extra.length, extra.reverseAux b.actions,
        out.signals.reverseAux b.events,
        by simp [List.reverseAux_eq, b.boundary]; omega,
        by simp [List.reverseAux_eq, List.reverse_append, run_append, b.simulated,
          simulateFrom_ok game h]⟩
    | .error (.rejected i a) => .error (.rejected (b.nextTick + i) a)
    | .error e => .error e

@[simp] theorem extend_nil : b.extend [] = .ok b := rfl

-- Reuse the prefix for empty or silent extensions.
private def finish {α : Type} (prior rev : List α) : List α :=
  if rev.isEmpty then prior else prior ++ rev.reverse

private theorem finish_eq {α : Type} (prior rev : List α) :
    finish prior rev = prior ++ rev.reverse := by
  cases rev <;> simp [finish]

/-- Restore chronological inputs and signals once before editing or confirming.
This uses the cached state without executing any game steps. -/
def toLive : Live game :=
  ⟨origin.first, origin.base, finish origin.provisional b.actions,
    ⟨b.state, finish origin.forecast.signals b.events⟩,
    by simp [finish_eq, run_append, origin.simulated, b.simulated]⟩

@[simp] theorem toLive_buffer (l : Live game) : l.buffer.toLive = l := rfl

@[simp] theorem nextTick_eq : b.nextTick = b.toLive.first + b.toLive.provisional.length := by
  simp [toLive, finish_eq, b.boundary, Nat.add_assoc]

/-- Flushing after an extension agrees with extending the flushed forecast,
including failures and the absolute position of the first rejection. -/
theorem toLive_extend (extra : List A) :
    (b.extend extra).map toLive = b.toLive.extend extra := by
  unfold extend Live.extend
  split
  · rfl
  · unfold Internal.extendForecast
    simp only [toLive, finish_eq]
    split
    · rename_i out h
      split <;> rename_i _ k <;> rw [h] at k
      · contradiction
      · simp [finish_eq] at k
        simp [Except.map, toLive, finish_eq, List.reverseAux_eq, List.reverse_append, List.append_assoc]
        rw [← k]
        cases out.signals <;> simp
    · rename_i i a h
      split <;> rename_i _ k <;> rw [h] at k
      · simp [finish_eq] at k
        simp [Except.map, ← k, toLive, finish_eq, Nat.add_assoc]
      · contradiction
    · rename_i err other h
      obtain ⟨_, _, _, _, _, _, _, why⟩ := simulateFrom_error game h
      exact False.elim (other _ _ why)

end Buffer

/-- Attach a buffered extension to its original prediction, sharing the confirmed log. -/
def withBuffer (p : Prediction game) (b : Buffer p.compact) : Prediction game :=
  ⟨p.confirmed, p.checkpoint, p.trusted, b.toLive.provisional, b.toLive.forecast,
    b.toLive.simulated⟩

@[simp] theorem compact_withBuffer (p : Prediction game) (b : Buffer p.compact) :
    (p.withBuffer b).compact = b.toLive := rfl

@[simp] theorem withBuffer_buffer (p : Prediction game) :
    p.withBuffer p.compact.buffer = p := rfl

/-- Attach a buffered extension without materializing the journal's confirmed log. -/
def Journal.withBuffer (j : Journal game) (b : Buffer j.live) : Journal game :=
  match j with
  | ⟨_, actions, events, boundary, trusted⟩ => ⟨b.toLive, actions, events, boundary, trusted⟩

@[simp] theorem Journal.live_withBuffer (j : Journal game) (b : Buffer j.live) :
    (j.withBuffer b).live = b.toLive := by cases j; rfl

@[simp] theorem Journal.withBuffer_buffer (j : Journal game) :
    j.withBuffer j.live.buffer = j := by cases j; rfl

/-- A buffered extension keeps the same checkpoint, pending inputs, output
and failures as a direct extension of the full prediction. -/
theorem withBuffer_extend (p : Prediction game) (b : Buffer p.compact) (extra : List A) :
    (b.extend extra).map p.withBuffer = (p.withBuffer b).extend extra := by
  have h := b.toLive_extend extra
  rw [← compact_withBuffer, compact_extend] at h
  cases x : b.extend extra <;> cases y : (p.withBuffer b).extend extra <;>
    simp [x, y, Except.map] at h ⊢
  · exact h
  · rename_i next q
    obtain ⟨inputsEq, checkpointEq, _⟩ := (p.withBuffer b).extend_ok y
    have pending := congrArg Live.provisional h
    have forecast := congrArg Live.forecast h
    cases q
    simp only [compact, withBuffer] at inputsEq checkpointEq pending forecast ⊢
    subst_vars
    rfl

/-- Buffering before or after starting a journal preserves the confirmed history. -/
theorem journal_withBuffer (p : Prediction game) (b : Buffer p.compact) :
    (p.withBuffer b).journal = p.journal.withBuffer b := rfl

theorem Journal.withBuffer_extend (j : Journal game) (b : Buffer j.live) (extra : List A) :
    (b.extend extra).map j.withBuffer = (j.withBuffer b).extend extra := by
  obtain ⟨p, rfl⟩ : ∃ p : Prediction game, j = p.journal :=
    ⟨j.toPrediction, j.journal_toPrediction.symm⟩
  change Buffer p.compact at b
  rw [← journal_withBuffer, extend_journal, ← Prediction.withBuffer_extend]
  change (Except.map (fun x : Buffer p.compact => p.journal.withBuffer x) (b.extend extra)) = _
  cases b.extend extra <;> rfl

end Gamelib.System.Prediction
