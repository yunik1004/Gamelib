import Gamelib.Core.Foundation.Types
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.CueWindow.Batch

/-! Track feedback windows across game transitions with one tick or a batch per input. -/

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → CueTick E K C I)
  (closed : S → Bool)

/-- Add relative response windows to a game with one tick per accepted input.
Each transition emits at most one problem. No full trace is stored. -/
def watch : System (S × List (CueWindow E K C I)) A (CueTickIssue E I) where
  initial := (game.initial,[])
  step current a := do
    let out ← game.step current.1 a
    let tick := read current.1 a out
    let problem := tick.check current.2 program (closed out.state)
    return ⟨(out.state,tick.retain current.2 program),problem.toList⟩

theorem watch_endpoint (s : S) (windows : List (CueWindow E K C I)) (path : List A) :
    ((program.watch game read closed).endpoint (s,windows) path).map Prod.fst =
      game.endpoint s path := by
  induction path generalizing s windows with
  | nil => rfl
  | cons a rest ih =>
    rw [System.endpoint,System.endpoint]
    cases h : game.step s a with
    | none => simp [watch,h]
    | some out => simp [watch,h] at ih ⊢; exact ih _ _

-- Track every age cutoff so the next tick can shift the bound by one.
private def Bounded (rate horizon : Nat) (ws : List (CueWindow E K C I)) : Prop :=
  (∀ w ∈ ws, w.age < horizon) ∧
    ∀ n : Nat, (ws.filter fun w => w.age < n).length ≤ rate * n

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem Bounded.length_le {rate horizon : Nat} {ws : List (CueWindow E K C I)}
    (h : Bounded rate horizon ws) : ws.length ≤ rate * horizon := by
  have all : (ws.filter fun w => w.age < horizon) = ws :=
    List.filter_eq_self.mpr fun w hw => decide_eq_true (h.1 w hw)
  simpa only [all] using h.2 horizon

omit [DecidableEq C] [DecidableEq I] in
private theorem retain_bound {rate horizon : Nat} {ws : List (CueWindow E K C I)}
    (tick : CueTick E K C I) (size : tick.triggers.length ≤ rate)
    (deadlines : ∀ k, ∀ r ∈ program.responses k, r.delay.last ≤ horizon)
    (ih : Bounded rate horizon ws) : Bounded rate horizon (tick.retain ws program) := by
  constructor
  · intro w mem
    obtain ⟨_,r,hr,active⟩ := (tick.retain_iff ws program w).mp mem
    exact Nat.lt_of_lt_of_le active (deadlines _ _ hr)
  · intro n
    apply Nat.le_trans (List.Sublist.length_le
      (List.Sublist.filter (fun w => decide (w.age < n))
        (show (tick.retain ws program).Sublist (tick.windows ws) from
          List.filter_sublist)))
    cases n with
    | zero => simp
    | succ n =>
      have prior := ih.2 n
      simp [CueTick.windows,List.filter_map,List.filter_append,Function.comp_def,
        CueWindow.record,Nat.mul_succ]
      have := List.length_filter_le (fun _ => true) tick.triggers
      omega

/-- If at most rate triggers arrive per tick and each delay ends by horizon,
the monitor retains at most rate times horizon windows at every depth. -/
theorem watch_bound (rate horizon : Nat)
    (arrivals : ∀ s a out, game.step s a = some out → (read s a out).triggers.length ≤ rate)
    (deadlines : ∀ k, ∀ r ∈ program.responses k, r.delay.last ≤ horizon)
    {x} (seen : (program.watch game read closed).Reachable x) :
    x.2.length ≤ rate * horizon := by
  suffices Bounded rate horizon x.2 from this.length_le
  induction seen with
  | start => simp [watch,Bounded]
  | @next prev a out _ hit ih =>
    cases step : game.step prev.1 a with
    | none => simp [watch,step] at hit
    | some c =>
      simp [watch,step] at hit
      subst out
      exact retain_bound program (read prev.1 a c) (arrivals _ _ _ step) deadlines ih

end CueProgram
end Gamelib

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I)
variable (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

/-- Each accepted input supplies zero or more ticks. This monitor emits
only the first failure and then stops accepting inputs. -/
def watchBatches : System (S × Option (List (CueWindow E K C I))) A (CueBatchIssue E I) where
  initial := (game.initial,some [])
  step current a := do
    let previous ← current.2
    let out ← game.step current.1 a
    match program.runTicks previous (read current.1 a out) (closed out.state) with
    | .ok next => return ⟨(out.state,some next),[]⟩
    | .error issue => return ⟨(out.state,none),[issue]⟩

private theorem runTicks_bound {rate horizon : Nat} {previous next : List (CueWindow E K C I)}
    {ticks : List (CueTick E K C I)} {finish : Bool} {offset : Nat}
    (arrivals : ∀ tick ∈ ticks, tick.triggers.length ≤ rate)
    (deadlines : ∀ k, ∀ r ∈ program.responses k, r.delay.last ≤ horizon)
    (init : Bounded rate horizon previous)
    (ok : program.runTicks previous ticks finish offset = .ok next) :
    Bounded rate horizon next := by
  induction ticks generalizing previous offset with
  | nil =>
    cases finish <;> cases previous <;> simp [runTicks] at ok <;> subst next <;> exact init
  | cons tick rest ih =>
    rw [runTicks_cons] at ok
    split at ok
    · contradiction
    exact ih (fun t m => arrivals t (by simp [m]))
      (retain_bound program tick (arrivals tick (by simp)) deadlines init) ok

/-- A per-tick arrival limit bounds pending windows after every successful batch.
Empty batches leave the bound unchanged, regardless of the number of inputs. -/
theorem watchBatches_bound (rate horizon : Nat)
    (arrivals : ∀ s a out, game.step s a = some out →
      ∀ tick ∈ read s a out, tick.triggers.length ≤ rate)
    (deadlines : ∀ k, ∀ r ∈ program.responses k, r.delay.last ≤ horizon)
    {s : S} {ws : List (CueWindow E K C I)}
    (seen : (program.watchBatches game read closed).Reachable (s,some ws)) :
    ws.length ≤ rate * horizon := by
  have aux {x} (h : (program.watchBatches game read closed).Reachable x) :
      ∀ windows, x.2 = some windows → Bounded rate horizon windows := by
    induction h with
    | start => simp [watchBatches,Bounded]
    | @next prev a out _ hit ih =>
      cases pending : prev.2 with
      | none => simp [watchBatches,pending] at hit
      | some prior =>
        cases step : game.step prev.1 a with
        | none => simp [watchBatches,pending,step] at hit
        | some c =>
          cases ok : program.runTicks prior (read prev.1 a c) (closed c.state) with
          | error e =>
            simp [watchBatches,pending,step,ok] at hit
            subst out
            simp
          | ok next =>
            simp [watchBatches,pending,step,ok] at hit
            subst out
            intro windows eq
            cases eq
            exact runTicks_bound program (arrivals _ _ _ step) deadlines (ih _ pending) ok
  exact (aux seen ws rfl).length_le

end CueProgram
end Gamelib
