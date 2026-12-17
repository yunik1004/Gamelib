import Gamelib.Verification.Reachability.Permitted
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Result

/-! Validate a supplied path under fixed or state-dependent choices. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E)

/-- Reach a goal by replaying only the supplied actions. -/
def Reaches (actions : List A) (goal : S → Bool) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ out, m.replay path = some out ∧ goal out.state = true

def ReachesBy (choices : S → List A) (goal : S → Bool) (path : List A) :=
  m.Permitted choices m.initial path ∧ ∃ out, m.replay path = some out ∧ goal out.state = true

/-- The guarantees of each search result concern only the supplied actions. -/
def RouteSpec (actions : List A) (limit : Nat) (goal : S → Bool) : RouteResult A → Prop :=
  RouteResult.Spec (m.Reaches actions goal) limit

/-- Replay a path from the supplied state. Each step must be available
at its source and accepted by the system. -/
def endpointBy [DecidableEq A] (choices : S → List A) : S → List A → Option S
  | s, [] => some s
  | s, a::rest => do
    guard (a ∈ choices s)
    let c ← m.step s a
    endpointBy choices c.state rest

/-- Resume a checked recording at its endpoint. A failed prefix rejects the entire path. -/
theorem endpointBy_append [DecidableEq A] (choices : S → List A) (s : S) (xs ys : List A) :
    m.endpointBy choices s (xs ++ ys) =
      (m.endpointBy choices s xs).bind fun t => m.endpointBy choices t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    by_cases mem : a ∈ choices s
    · cases h : m.step s a <;> simp [endpointBy,guard,mem,h,ih]
    · simp [endpointBy,guard,mem,failure]

theorem endpointBy_eq_some_iff [DecidableEq A] (choices : S → List A) (s : S) (path : List A) (t : S) :
    m.endpointBy choices s path = some t ↔
      m.Permitted choices s path ∧ m.endpoint s path = some t := by
  induction path generalizing s with
  | nil => simp [endpointBy,Permitted,endpoint]
  | cons a rest ih =>
    by_cases mem : a ∈ choices s
    · cases h : m.step s a <;> simp [endpointBy,guard,mem,h,Permitted,endpoint,ih]
    · simp [endpointBy,guard,mem,failure,Permitted]

theorem reachesBy_iff_endpointBy [DecidableEq A] (choices : S → List A) (goal : S → Bool)
    (path : List A) :
    m.ReachesBy choices goal path ↔ (m.endpointBy choices m.initial path).any goal := by
  rw [Option.any_eq_true]
  simp only [endpointBy_eq_some_iff,endpoint_eq,Option.map_eq_some_iff]
  unfold ReachesBy replay
  grind

theorem reachesBy_fixed (actions : List A) (goal : S → Bool) (path : List A) :
    m.ReachesBy (fun _ => actions) goal path ↔ m.Reaches actions goal path := by
  apply and_congr_left
  rintro ⟨out,run,_⟩
  apply m.permitted_fixed_iff actions (t := out.state)
  rw [endpoint_eq]
  exact congrArg (Option.map Change.state) run

theorem covered_trace {actions : List A}
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) :
    ∃ path, (∀ a ∈ path, a ∈ actions) ∧
      ∃ events, m.runFrom m.initial path = some ⟨s,events⟩ := by
  obtain ⟨path,events,run⟩ := (m.reachable_iff_replay s).mp reachable
  exact ⟨path,m.run_covered covers .start run,events,run⟩

end Gamelib.System
