import Gamelib.Simulation.Dynamics.Reachability

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

/-- Translate states, inputs and signal batches together. The batch translation
must preserve the empty log and concatenation. A failed step must fail in both systems. -/
theorem runFrom_translate {T B F : Type} (target : System T B F)
    (state : S → T) (input : A → B) (signals : List E → List F)
    (empty : signals [] = [])
    (append : ∀ xs ys, signals (xs ++ ys) = signals xs ++ signals ys)
    (step : ∀ s a, target.step (state s) (input a) =
      (m.step s a).map fun c => ⟨state c.state,signals c.signals⟩)
    (s : S) (xs : List A) :
    target.runFrom (state s) (xs.map input) =
      (m.runFrom s xs).map fun c => ⟨state c.state,signals c.signals⟩ := by
  induction xs generalizing s with
  | nil => simp [runFrom,empty]
  | cons a xs ih =>
    rw [List.map_cons,runFrom,runFrom,step]
    cases m.step s a with
    | none => rfl
    | some c => cases tail : m.runFrom c.state xs <;> simp [ih,tail,append]

/-- Extract one channel from a combined log. A per-step projection preserves
the endpoint, signal order and rejection of every finite input sequence. -/
theorem runFrom_filterMap {F : Type} (target : System S A F) (select : E → Option F)
    (step : ∀ s a, target.step s a =
      (m.step s a).map fun c => ⟨c.state,c.signals.filterMap select⟩)
    (s : S) (xs : List A) :
    target.runFrom s xs =
      (m.runFrom s xs).map fun c => ⟨c.state,c.signals.filterMap select⟩ := by
  simpa using m.runFrom_translate target id id (List.filterMap select) rfl
    (fun _ _ => List.filterMap_append) step s xs

/-- A projection that commutes with each transition preserves rejected
recordings, the projected final state and the order of selected signals. -/
theorem runFrom_project {T B : Type} (target : System T B E)
    (state : S → T) (input : A → B) (keep : E → Bool)
    (step : ∀ s a, target.step (state s) (input a) =
      (m.step s a).map fun c => ⟨state c.state,c.signals.filter keep⟩)
    (s : S) (xs : List A) :
    target.runFrom (state s) (xs.map input) =
      (m.runFrom s xs).map fun c => ⟨state c.state,c.signals.filter keep⟩ :=
  m.runFrom_translate target state input (List.filter keep) rfl
    List.filter_append step s xs

variable {F G : Type} (emit : E → List F)

/-- Drop, rename or expand signals in order. Retain the original state,
inputs and transition failures. -/
def mapSignals : System S A F where
  initial := m.initial
  step s a := (m.step s a).map fun c => ⟨c.state,c.signals.flatMap emit⟩

theorem mapSignals_runFrom (s : S) (xs : List A) :
    (m.mapSignals emit).runFrom s xs =
      (m.runFrom s xs).map fun c => ⟨c.state,c.signals.flatMap emit⟩ := by
  simpa using m.runFrom_translate (m.mapSignals emit) id id (List.flatMap emit) rfl
    (fun _ _ => List.flatMap_append) (fun _ _ => rfl) s xs

theorem mapSignals_replay (xs : List A) :
    (m.mapSignals emit).replay xs =
      (m.replay xs).map fun c => ⟨c.state,c.signals.flatMap emit⟩ :=
  m.mapSignals_runFrom emit m.initial xs

theorem mapSignals_endpoint (s : S) (xs : List A) :
    (m.mapSignals emit).endpoint s xs = m.endpoint s xs := by
  rw [endpoint_eq,endpoint_eq,mapSignals_runFrom]
  simp [Function.comp_def]

theorem mapSignals_reachable (s : S) :
    (m.mapSignals emit).Reachable s ↔ m.Reachable s := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | @next prev a change _ step ih =>
      obtain ⟨c,ok,eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      exact .next ih ok
  · intro h
    induction h with
    | start => exact .start
    | @next prev a c _ step ih =>
      exact Reachable.next (a := a) (c := ⟨c.state,c.signals.flatMap emit⟩) ih
        (by simp [mapSignals,step])

theorem mapSignals_comp (next : F → List G) :
    (m.mapSignals emit).mapSignals next =
      m.mapSignals (fun e => (emit e).flatMap next) := by
  simp [mapSignals,Function.comp_def,List.flatMap_assoc]

end Gamelib.System
