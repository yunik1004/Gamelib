import Gamelib.Simulation.Prediction

/-! Advance the confirmed boundary and release each newly confirmed signal in order. -/

namespace Gamelib.System.Prediction

variable {S A E : Type} {game : System S A E}

section
variable {base : S} {pending : List A} {forecast : Change S E}
    (accepted : game.runFrom base pending = some forecast)

include accepted in
private theorem splitRun (n : Nat) :
    ∃ left right,
      game.runFrom base (pending.take n) = some left ∧
      game.runFrom left.state (pending.drop n) = some right ∧
      forecast = ⟨right.state,left.signals ++ right.signals⟩ := by
  have run := accepted
  rw [← List.take_append_drop n pending,run_append] at run
  cases h : game.runFrom base (pending.take n) with
  | none => simp [h] at run
  | some left =>
    cases k : game.runFrom left.state (pending.drop n) with
    | none => simp [h,k] at run
    | some right =>
      simp [h,k] at run
      exact ⟨left,right,rfl,k,run.symm⟩

/-- Run the first `n` pending inputs of a certified forecast. A count beyond
the pending list takes the whole list, following `List.take`. -/
@[inline] def prefixChange (n : Nat) : Change S E :=
  (game.runFrom base (pending.take n)).get (by
    obtain ⟨_,_,h,_⟩ := splitRun accepted n
    simp [h])

/-- The prefix determines the next checkpoint. Dropping the signals it emits
from the forecast gives exactly the signals of the remaining inputs. -/
theorem prefixChange_spec (n : Nat) :
    let added := prefixChange accepted n
    game.runFrom base (pending.take n) = some added ∧
    game.runFrom added.state (pending.drop n) =
      some ⟨forecast.state,forecast.signals.drop added.signals.length⟩ ∧
    forecast.signals = added.signals ++ forecast.signals.drop added.signals.length := by
  have eq : game.runFrom base (pending.take n) = some (prefixChange accepted n) :=
    (Option.some_get _).symm
  refine ⟨eq,?_⟩
  obtain ⟨left,right,h,k,out⟩ := splitRun accepted n
  rw [Option.some.inj (eq.symm.trans h),out]
  simp [k]

/-- Split the forecast into the confirmed change, pending inputs and pending signals.
Both prediction representations use this operation when advancing their boundary. -/
def Internal.splitForecast (n : Nat) : Change S E × List A × List E :=
  let added := prefixChange accepted n
  (added, pending.drop n, forecast.signals.drop added.signals.length)

private def splitForecastFast (n : Nat) : Change S E × List A × List E :=
  let rest := pending.drop n
  if rest.isEmpty then (forecast, [], [])
  else
    let added := prefixChange accepted n
    (added, rest, forecast.signals.drop added.signals.length)

@[csimp] private theorem splitForecast_eq : @Internal.splitForecast = @splitForecastFast := by
  funext S A E game base pending forecast accepted n
  unfold Internal.splitForecast splitForecastFast
  dsimp only
  split
  · rename_i empty
    have done := List.isEmpty_iff.mp empty
    have full := List.take_append_drop n pending
    rw [done,List.append_nil] at full
    have result := (prefixChange_spec accepted n).1
    rw [full, accepted] at result
    rw [← Option.some.inj result,done,List.drop_length]
  · rfl

end

variable (p : Prediction game)

-- Silent ticks can advance the checkpoint without copying earlier signals.
private def commit (prior added : List E) : List E :=
  if added.isEmpty then prior else prior ++ added

private theorem commit_eq (prior added : List E) : commit prior added = prior ++ added := by
  cases added <;> simp [commit]

private def advance (n : Nat) : Prediction game × List E :=
  let result := Internal.splitForecast p.simulated n
  let added := result.1
  let next : Prediction game := {
    confirmed := p.confirmed ++ (p.provisional.take n).toArray
    checkpoint := ⟨added.state,commit p.checkpoint.signals added.signals⟩
    trusted := by
      have base := p.trusted
      unfold replay at base ⊢
      simp [run_append,base,(prefixChange_spec p.simulated n).1,added,result,Internal.splitForecast,commit_eq]
    provisional := result.2.1
    forecast := ⟨p.forecast.state,result.2.2⟩
    simulated := (prefixChange_spec p.simulated n).2.1 }
  (next,added.signals)

/-- Confirm all ticks strictly before the absolute boundary and return just the
signals newly committed by this call. Moving backwards returns `.confirmed`.
Advancing beyond the input log returns `.outOfRange`. A repeated boundary
returns no signals. A full acknowledgement reuses the forecast. A partial one runs
only the newly confirmed inputs. -/
def confirmBefore (stop : Nat) : Except (Failure A) (Prediction game × List E) :=
  if stop < p.confirmed.size then .error (.confirmed stop)
  else if stop = p.confirmed.size then .ok (p,[])
  else
    let n := stop - p.confirmed.size
    if p.provisional[n-1]?.isSome then .ok (p.advance n)
    else .error (.outOfRange stop)

@[simp] theorem confirmBefore_self : p.confirmBefore p.confirmed.size = .ok (p,[]) := by
  simp [confirmBefore]

theorem confirmBefore_error_iff (stop : Nat) (e : Failure A) :
    p.confirmBefore stop = .error e ↔
      (stop < p.confirmed.size ∧ e = .confirmed stop) ∨
      (p.inputs.length < stop ∧ e = .outOfRange stop) := by
  simp [confirmBefore,inputs]
  grind

/-- The new log has the same inputs, final state and complete signal sequence.
The returned signals are precisely the output of the newly confirmed ticks. -/
theorem confirmBefore_ok {stop : Nat} {next : Prediction game} {signals : List E}
    (ok : p.confirmBefore stop = .ok (next,signals)) :
    p.confirmed.size ≤ stop ∧ next.confirmed.size = stop ∧ next.inputs = p.inputs ∧
      next.output = p.output ∧
      game.runFrom p.checkpoint.state (p.provisional.take (stop - p.confirmed.size)) =
        some ⟨next.checkpoint.state,signals⟩ ∧
      next.checkpoint.signals = p.checkpoint.signals ++ signals ∧
      p.forecast.signals = signals ++ next.forecast.signals := by
  unfold confirmBefore at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i same
      cases ok
      simp [same,runFrom]
    · dsimp only at ok
      split at ok
      · rename_i bound
        simp at bound
        have nle : stop - p.confirmed.size ≤ p.provisional.length := by omega
        have eq := Except.ok.inj ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        refine ⟨by omega,?_,?_,?_,?_,commit_eq _ _,(prefixChange_spec p.simulated _).2.2⟩
        · simp [List.length_take,Nat.min_eq_left nle]; omega
        · simp [inputs,List.append_assoc,Internal.splitForecast]
        · exact Option.some.inj (by
            rw [← replay_eq,← p.replay_eq]
            simp [inputs,List.append_assoc,Internal.splitForecast])
        · exact (prefixChange_spec p.simulated _).1
      · contradiction

/-- The absolute boundary cuts the original log into the new confirmed and
provisional inputs. The new checkpoint certifies exactly the confirmed side. -/
theorem confirmBefore_checkpoint {stop : Nat} {next : Prediction game} {signals : List E}
    (ok : p.confirmBefore stop = .ok (next,signals)) :
    next.confirmed.toList = p.inputs.take stop ∧ next.provisional = p.inputs.drop stop ∧
      game.replay (p.inputs.take stop) = some next.checkpoint := by
  obtain ⟨_,size,log,_⟩ := p.confirmBefore_ok ok
  have len : next.confirmed.toList.length = stop := by simpa using size
  rw [← log,← len,inputs,List.take_append_length,List.drop_append_length]
  exact ⟨rfl,rfl,next.trusted⟩

end Gamelib.System.Prediction
