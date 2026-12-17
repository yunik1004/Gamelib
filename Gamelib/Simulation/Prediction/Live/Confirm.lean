import Gamelib.Simulation.Prediction.Live.Basic
import Gamelib.Simulation.Prediction.Confirm

/-! Confirm a prefix of the live prediction and release its signals without
retaining the acknowledged input or signal history. -/

namespace Gamelib.System.Prediction
variable {S A E : Type} {game : System S A E}

namespace Live
variable (p : Live game)

private def advance (stop : Nat) : Live game × List E :=
  let n := stop - p.first
  let result := Internal.splitForecast p.simulated n
  let added := result.1
  let next : Live game := {
    first := stop
    base := added.state
    provisional := result.2.1
    forecast := ⟨p.forecast.state,result.2.2⟩
    simulated := (prefixChange_spec p.simulated n).2.1 }
  (next,added.signals)

/-- Confirm ticks strictly before the absolute boundary. Reuse a fully confirmed forecast or run
only the newly confirmed prefix. Release its signals in order. An earlier boundary gives
`.confirmed`, and a boundary beyond the log gives `.outOfRange`. -/
def confirmBefore (stop : Nat) : Except (Failure A) (Live game × List E) :=
  if stop < p.first then .error (.confirmed stop)
  else if stop = p.first then .ok (p,[])
  else if p.provisional[stop - p.first - 1]?.isSome then .ok (p.advance stop)
  else .error (.outOfRange stop)

@[simp] theorem confirmBefore_self : p.confirmBefore p.first = .ok (p,[]) := by
  simp [confirmBefore]

theorem confirmBefore_error_iff (stop : Nat) (e : Failure A) :
    p.confirmBefore stop = .error e ↔
      (stop < p.first ∧ e = .confirmed stop) ∨
      (p.first + p.provisional.length < stop ∧ e = .outOfRange stop) := by
  simp [confirmBefore]
  grind

/-- The new base state and released signals come from exactly the confirmed
part. The remaining forecast has the same final state and the unreleased signals. -/
theorem confirmBefore_ok {stop : Nat} {next : Live game} {signals : List E}
    (ok : p.confirmBefore stop = .ok (next,signals)) :
    p.first ≤ stop ∧ next.first = stop ∧
    next.provisional = p.provisional.drop (stop - p.first) ∧
    game.runFrom p.base (p.provisional.take (stop - p.first)) = some ⟨next.base,signals⟩ ∧
    next.forecast.state = p.forecast.state ∧ p.forecast.signals = signals ++ next.forecast.signals := by
  unfold confirmBefore at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i same
      cases ok
      simp [same,runFrom]
    · split at ok
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
        obtain ⟨run,_,eq⟩ := prefixChange_spec p.simulated (stop - p.first)
        exact ⟨by omega,rfl,rfl,run,rfl,eq⟩
      · contradiction

variable {p q r : Live game} {mid stop : Nat} {first second : List E}

/-- The absolute boundary, checkpoint state and pending inputs determine the forecast. -/
theorem eq_of_inputs (boundary : p.first = q.first) (base : p.base = q.base)
    (pending : p.provisional = q.provisional) : p = q := by
  have sim := p.simulated
  rw [base,pending] at sim
  have forecast := Option.some.inj (sim.symm.trans q.simulated)
  cases p; cases q
  simp_all only

private theorem upper (h : p.confirmBefore stop = .ok (q,first)) :
    stop ≤ p.first + p.provisional.length := by
  apply Nat.le_of_not_lt; intro bad
  have err := (p.confirmBefore_error_iff stop (.outOfRange stop)).mpr (.inr ⟨bad,rfl⟩)
  rw [h] at err
  contradiction

/-- Two consecutive acknowledgements deliver the same signals in order and
leave the same live window as one acknowledgement at the second boundary.
This also holds when the client starts from an external checkpoint. -/
theorem confirmBefore_trans (a : p.confirmBefore mid = .ok (q,first))
    (b : q.confirmBefore stop = .ok (r,second)) :
    p.confirmBefore stop = .ok (r,first ++ second) := by
  obtain ⟨lo,sz,left,run,_⟩ := p.confirmBefore_ok a
  obtain ⟨lo',sz',left',run',_⟩ := q.confirmBefore_ok b
  have sum : stop - p.first = mid - p.first + (stop - q.first) := by omega
  cases h : p.confirmBefore stop with
  | error e =>
    have hi := upper a
    have hi' := upper b
    rw [left,List.length_drop] at hi'
    have bad := (p.confirmBefore_error_iff stop e).mp h
    omega
  | ok pair =>
    obtain ⟨next,signals⟩ := pair
    obtain ⟨_,sz'',left'',run'',_⟩ := p.confirmBefore_ok h
    rw [sum,List.take_add,run_append,run,← left] at run''
    simp [run'] at run''
    have same : next = r := by
      apply eq_of_inputs (sz''.trans sz'.symm) run''.1.symm
      rw [left'',sum,left',left,List.drop_drop]
    rw [same,run''.2]

end Live

/-- Discarding the confirmed history before confirmation preserves both the
released signals and the live window, including errors at the same absolute tick. -/
theorem compact_confirmBefore (p : Prediction game) (stop : Nat) :
    p.compact.confirmBefore stop =
      (p.confirmBefore stop).map (fun (q,signals) => (q.compact,signals)) := by
  cases full : p.confirmBefore stop with
  | error e =>
    apply (p.compact.confirmBefore_error_iff stop e).mpr
    simpa [compact,inputs] using (p.confirmBefore_error_iff _ _).mp full
  | ok pair =>
    obtain ⟨q,signals⟩ := pair
    obtain ⟨lo,size,log,_,run,_,_⟩ := p.confirmBefore_ok full
    obtain ⟨_,rest,_⟩ := p.confirmBefore_checkpoint full
    cases live : p.compact.confirmBefore stop with
    | error e =>
      have bad := (p.compact.confirmBefore_error_iff _ _).mp live
      have hi : q.confirmed.size ≤ q.inputs.length := by simp [inputs]
      rw [size,log] at hi
      simp [compact] at bad
      simp [inputs] at hi
      omega
    | ok result =>
      obtain ⟨next,delivered⟩ := result
      obtain ⟨_,size',left,replay,_,_⟩ := p.compact.confirmBefore_ok live
      have same := Option.some.inj (replay.symm.trans run)
      have base : next.base = q.checkpoint.state := congrArg Change.state same
      have signalsEq : delivered = signals := congrArg Change.signals same
      have restEq : next.provisional = q.provisional := by
        have split : stop = p.confirmed.toList.length + (stop - p.confirmed.size) := by
          simp; omega
        rw [inputs,split,List.drop_length_add_append] at rest
        exact left.trans rest.symm
      have eq : next = q.compact := Live.eq_of_inputs (size'.trans size.symm) base restEq
      rw [eq,signalsEq]
      rfl

end Gamelib.System.Prediction
