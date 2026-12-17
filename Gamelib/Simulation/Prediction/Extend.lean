import Gamelib.Simulation.Prediction

/-! Append provisional inputs starting at the cached forecast. -/

namespace Gamelib.System.Prediction

variable {S A E : Type} {game : System S A E} (p : Prediction game)

namespace Internal

variable (game : System S A E) (first : Nat) (inputs : List A) (forecast : Change S E)
  (extra : List A)

-- Simulate at local tick zero. Only a rejection needs the length of the old
-- window. The caller appends inputs on success and keeps or drops the checkpoint log.
@[inline] def extendForecast : Except (Failure A) (Change S E) :=
  match simulateFrom game forecast.state 0 extra with
  | .ok out => .ok ⟨out.state,if out.signals.isEmpty then forecast.signals
      else forecast.signals ++ out.signals⟩
  | .error (.rejected i a) => .error (.rejected (first + inputs.length + i) a)
  | .error why => .error why

variable {game first inputs forecast extra}

theorem extendForecast_ok {base : S} {out : Change S E}
    (run : game.runFrom base inputs = some forecast)
    (ok : extendForecast game first inputs forecast extra = .ok out) :
    game.runFrom base (inputs ++ extra) = some out := by
  rw [run_append,run]
  unfold extendForecast at ok
  split at ok <;> try contradiction
  rename_i chunk h
  cases ok
  cases events : chunk.signals <;> simp [simulateFrom_ok game h,events]

theorem extendForecast_error {e : Failure A}
    (bad : extendForecast game first inputs forecast extra = .error e) :
    ∃ before a after s, extra = before ++ a :: after ∧
      game.endpoint forecast.state before = some s ∧ game.step s a = none ∧
      e = .rejected (first + inputs.length + before.length) a := by
  unfold extendForecast at bad
  split at bad
  · contradiction
  · rename_i i a h
    obtain ⟨before,x,after,s,eq,run,no,why⟩ := simulateFrom_error game h
    cases bad
    simp only [Nat.zero_add] at why
    cases why
    exact ⟨before,a,after,s,eq,run,no,rfl⟩
  · rename_i e' other h
    obtain ⟨before,x,after,s,eq,run,no,why⟩ := simulateFrom_error game h
    exact False.elim (other _ _ why)

end Internal

/-- Append inputs after the forecast without stepping through the existing log.
Keep the checkpoint and confirmed array. A silent extension reuses the existing
forecast signals. Errors give the absolute tick of the first rejected input. -/
@[inline] def extend (extra : List A) : Except (Failure A) (Prediction game) :=
  if extra.isEmpty then .ok p else
    match h : Internal.extendForecast game p.confirmed.size p.provisional p.forecast extra with
    | .error why => .error why
    | .ok out => .ok ⟨p.confirmed,p.checkpoint,p.trusted,p.provisional ++ extra,out,
        Internal.extendForecast_ok p.simulated h⟩

@[simp] theorem extend_nil : p.extend [] = .ok p := rfl

/-- The confirmed boundary stays fixed. All newly appended inputs remain editable. -/
theorem extend_ok {extra : List A} {next : Prediction game} (ok : p.extend extra = .ok next) :
    next.confirmed = p.confirmed ∧ next.checkpoint = p.checkpoint ∧
      next.provisional = p.provisional ++ extra ∧ next.inputs = p.inputs ++ extra ∧
      game.replay (p.inputs ++ extra) = some next.output := by
  have same : next.confirmed = p.confirmed ∧ next.checkpoint = p.checkpoint ∧
      next.provisional = p.provisional ++ extra := by
    unfold extend at ok
    split at ok
    · rename_i empty
      cases List.isEmpty_iff.mp empty
      cases ok
      simp
    · split at ok <;> cases ok
      exact ⟨rfl,rfl,rfl⟩
  have log : next.inputs = p.inputs ++ extra := by simp [inputs,same.1,same.2.2]
  exact ⟨same.1,same.2.1,same.2.2,log,log ▸ next.replay_eq⟩

/-- The extension's own run starts at the previous forecast and contributes
only its new signals after all previously predicted signals. -/
theorem extend_signals {extra : List A} {next : Prediction game} (ok : p.extend extra = .ok next) :
    ∃ out, game.runFrom p.forecast.state extra = some out ∧
      next.forecast = ⟨out.state,p.forecast.signals ++ out.signals⟩ ∧
      next.output = ⟨out.state,p.output.signals ++ out.signals⟩ := by
  have tail := (p.extend_ok ok).2.2.1
  have run := next.simulated
  rw [(p.extend_ok ok).2.1,tail,run_append,p.simulated] at run
  cases h : game.runFrom p.forecast.state extra with
  | none => simp [h] at run
  | some out =>
    simp [h] at run
    exact ⟨out,rfl,run.symm,by simp [output,(p.extend_ok ok).2.1,← run]⟩

/-- Only the new segment can fail. The reported tick includes the confirmed
and provisional inputs and the successful part of the extension. -/
theorem extend_rejected {extra : List A} {e : Failure A} (bad : p.extend extra = .error e) :
    ∃ before a after s, extra = before ++ a :: after ∧
      game.endpoint p.forecast.state before = some s ∧ game.step s a = none ∧
      e = .rejected (p.inputs.length + before.length) a := by
  unfold extend at bad
  split at bad
  · contradiction
  · split at bad
    · rename_i h
      cases bad
      simpa only [inputs,List.length_append,Array.length_toList] using
        Internal.extendForecast_error h
    · contradiction

theorem extend_error {extra : List A} {e : Failure A} (bad : p.extend extra = .error e) :
    Rejected game (p.inputs ++ extra) e := by
  obtain ⟨before,a,after,s,eq,run,no,why⟩ := p.extend_rejected bad
  refine ⟨p.inputs ++ before,a,after,s,by simp [eq],?_,no,by simp [why]⟩
  have base := p.replay_eq
  unfold replay at base
  rw [endpoint_append,endpoint_eq,base]
  exact run

/-- Extension agrees with replay from the opening state, including rejection
and the exact order of every emitted signal. -/
theorem extend_replay (extra : List A) :
    (p.extend extra).toOption.map output = game.replay (p.inputs ++ extra) := by
  cases result : p.extend extra with
  | ok next => exact (p.extend_ok result).2.2.2.2.symm
  | error why => exact (p.extend_error result).replay_none.symm

end Gamelib.System.Prediction
