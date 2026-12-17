import Gamelib.Simulation.Prediction.Live

/-! Retain a replay certificate across frequent confirmations. The journal shares
older entries with each new snapshot and reconstructs chronological lists on demand. -/

namespace Gamelib.System.Prediction

variable {S A E : Type} {game : System S A E}

/-- A live forecast with the confirmed inputs and signals stored newest first.
Read the active window through `live` and export the complete history with
`toPrediction`. -/
structure Journal (game : System S A E) where
  live : Live game
  private actions : List A
  private events : List E
  private boundary : actions.length = live.first
  private trusted : game.replay actions.reverse = some ⟨live.base, events.reverse⟩

/-- Start a journal from any certified prediction, including its earlier releases. -/
def journal (p : Prediction game) : Journal game where
  live := p.compact
  actions := p.confirmed.toList.reverse
  events := p.checkpoint.signals.reverse
  boundary := by simp [compact]
  trusted := by simp [compact, p.trusted]

namespace Journal

variable (j : Journal game)

/-- Materialize the chronological history. This traverses all confirmed inputs
and signals. Use `live` between confirmations to avoid repeated traversals. -/
def toPrediction : Prediction game where
  confirmed := j.actions.reverse.toArray
  checkpoint := ⟨j.live.base, j.events.reverse⟩
  trusted := by simpa using j.trusted
  provisional := j.live.provisional
  forecast := j.live.forecast
  simulated := j.live.simulated

@[simp] theorem toPrediction_journal (p : Prediction game) : p.journal.toPrediction = p := by
  simp [journal, toPrediction, compact]

@[simp] theorem compact_toPrediction : j.toPrediction.compact = j.live := by
  simp [compact, toPrediction, j.boundary]

@[simp] theorem journal_toPrediction : j.toPrediction.journal = j := by
  simp [journal, toPrediction, compact, j.boundary]

private theorem advance_spec {stop : Nat} {l : Live game} {signals : List E}
    (ok : j.live.confirmBefore stop = .ok (l, signals)) :
    let actions := (j.live.provisional.take (stop - j.live.first)).reverseAux j.actions
    actions.length = l.first ∧
      game.replay actions.reverse = some ⟨l.base, (signals.reverseAux j.events).reverse⟩ := by
  obtain ⟨lo, size, _, run, _⟩ := j.live.confirmBefore_ok ok
  have bound : stop ≤ j.live.first + j.live.provisional.length := by
    apply Nat.le_of_not_lt
    intro h
    have err := (j.live.confirmBefore_error_iff stop (.outOfRange stop)).mpr
      (.inr ⟨by omega, rfl⟩)
    rw [ok] at err
    contradiction
  have trust := j.trusted
  unfold replay at trust ⊢
  simp [List.reverseAux_eq, List.reverse_append, j.boundary, size, run_append, trust, run]
  omega

/-- Release signals before an absolute boundary and retain each new input and
signal once. A repeated boundary is silent. Backward and excessive boundaries
return the same errors as `Prediction.confirmBefore`. -/
def confirmBefore (stop : Nat) : Except (Failure A) (Journal game × List E) :=
  match h : j.live.confirmBefore stop with
  | .error e => .error e
  | .ok (l, signals) =>
    .ok (⟨l, (j.live.provisional.take (stop - j.live.first)).reverseAux j.actions,
      signals.reverseAux j.events, (j.advance_spec h).1, (j.advance_spec h).2⟩, signals)

/-- Confirmation preserves the complete prediction, released signals and errors. -/
theorem confirmBefore_journal (p : Prediction game) (stop : Nat) :
    p.journal.confirmBefore stop =
      (p.confirmBefore stop).map (fun (q, signals) => (q.journal, signals)) := by
  unfold confirmBefore
  split
  · rename_i h
    change p.compact.confirmBefore _ = _ at h
    rw [compact_confirmBefore] at h
    cases k : p.confirmBefore stop <;> simp [k, Except.map] at h ⊢
    exact h.symm
  · rename_i l signals h
    change p.compact.confirmBefore _ = _ at h
    rw [compact_confirmBefore] at h
    cases k : p.confirmBefore stop with
    | error => simp [k, Except.map] at h
    | ok pair =>
      obtain ⟨q, out⟩ := pair
      simp [k, Except.map] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨lo, _, _, _, _, sig, _⟩ := p.confirmBefore_ok k
      have inputsEq := (p.confirmBefore_checkpoint k).1
      rw [inputs, List.take_append, List.take_of_length_le (by simpa using lo)] at inputsEq
      simp [Except.map, journal, compact, inputsEq, sig, List.reverseAux_eq, List.reverse_append]

private def update (result : Except (Failure A) (Live game))
    (preserves : ∀ l, result = .ok l → j.live.first = l.first ∧ j.live.base = l.base) :
    Except (Failure A) (Journal game) :=
  match result with
  | .error e => .error e
  | .ok l => .ok ⟨l, j.actions, j.events, j.boundary.trans (preserves l rfl).1,
      by rw [← (preserves l rfl).2]; exact j.trusted⟩

private theorem preserves {result : Except (Failure A) (Live game)}
    {full : Except (Failure A) (Prediction game)}
    (eq : result = full.map compact)
    (same : ∀ q, full = .ok q → q.confirmed = j.toPrediction.confirmed ∧
      q.checkpoint = j.toPrediction.checkpoint) :
    ∀ l, result = .ok l → j.live.first = l.first ∧ j.live.base = l.base := by
  intro l h
  rw [eq] at h
  cases k : full with
  | error => simp [k, Except.map] at h
  | ok q =>
    obtain ⟨a, b⟩ := same q k
    simp [k, Except.map] at h
    subst l
    simp [compact, a, b, toPrediction, j.boundary]

private theorem update_journal (p : Prediction game)
    {result : Except (Failure A) (Live game)} {full : Except (Failure A) (Prediction game)}
    (eq : result = full.map compact)
    (same : ∀ q, full = .ok q → q.confirmed = p.confirmed ∧ q.checkpoint = p.checkpoint)
    (pr) : p.journal.update result pr = full.map journal := by
  unfold update
  cases k : full with
  | error e => simp [k, Except.map] at eq; subst result; rfl
  | ok q =>
    obtain ⟨a, b⟩ := same q k
    simp [k, Except.map] at eq
    subst result
    simp [Except.map, journal, a, b]

/-- Run new provisional inputs from the forecast and share the confirmed history. -/
def extend (extra : List A) : Except (Failure A) (Journal game) :=
  j.update (j.live.extend extra) (j.preserves
    (by rw [← j.compact_toPrediction, compact_extend] : j.live.extend extra =
      (j.toPrediction.extend extra).map compact)
    fun _ h => ⟨(j.toPrediction.extend_ok h).1, (j.toPrediction.extend_ok h).2.1⟩)

theorem extend_journal (p : Prediction game) (extra : List A) :
    p.journal.extend extra = (p.extend extra).map journal :=
  update_journal p (p.compact_extend extra)
    (fun _ h => ⟨(p.extend_ok h).1, (p.extend_ok h).2.1⟩) _

/-- Apply absolute edits in request order, retaining the confirmed history.
Only the final replacement at each tick participates in the simulation. -/
def correctMany (edits : List (Nat × A)) : Except (Failure A) (Journal game) :=
  j.update (j.live.correctMany edits) (j.preserves
    (by rw [← j.compact_toPrediction, compact_correctMany] : j.live.correctMany edits =
      (j.toPrediction.correctMany edits).map compact)
    fun _ h => ⟨(j.toPrediction.correctMany_ok h).2.1, (j.toPrediction.correctMany_ok h).2.2.1⟩)

theorem correctMany_journal (p : Prediction game) (edits : List (Nat × A)) :
    p.journal.correctMany edits = (p.correctMany edits).map journal :=
  update_journal p (p.compact_correctMany edits)
    (fun _ h => ⟨(p.correctMany_ok h).2.1, (p.correctMany_ok h).2.2.1⟩) _

/-- Replace one provisional input at an absolute tick. -/
def correct (tick : Nat) (input : A) : Except (Failure A) (Journal game) :=
  j.correctMany [(tick, input)]

theorem correct_journal (p : Prediction game) (tick : Nat) (input : A) :
    p.journal.correct tick input = (p.correct tick input).map journal := by
  rw [correct, correctMany_journal, correctMany_singleton]

end Journal
end Gamelib.System.Prediction
