import Gamelib.Simulation.Dynamics.Reachability

/-! Check input availability at each step of a recording. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

/-- An input must be available where it occurs. -/
def Permitted (choices : S → List A) : S → List A → Prop
  | _, [] => True
  | s, a::rest => a ∈ choices s ∧ ∀ c, m.step s a = some c → Permitted choices c.state rest

theorem permitted_fixed (actions : List A) {s : S} {path : List A}
    (allowed : ∀ a ∈ path, a ∈ actions) : m.Permitted (fun _ => actions) s path := by
  induction path generalizing s with
  | nil => trivial
  | cons a rest ih =>
    exact ⟨allowed a (by simp),fun _ _ => ih (fun x h => allowed x (by simp [h]))⟩

/-- Split the choice checks at the endpoint of a successful prefix. -/
theorem permitted_append (choices : S → List A) {s t : S} {xs : List A}
    (prefixRun : m.endpoint s xs = some t) (ys : List A) :
    m.Permitted choices s (xs ++ ys) ↔
      m.Permitted choices s xs ∧ m.Permitted choices t ys := by
  induction xs generalizing s with
  | nil =>
    simp [endpoint] at prefixRun
    simp [Permitted,prefixRun]
  | cons a xs ih =>
    cases step : m.step s a with
    | none => simp [endpoint,step] at prefixRun
    | some c =>
      simp only [endpoint,step] at prefixRun
      simp [Permitted,step,ih prefixRun,and_assoc]

/-- With a successful replay, a fixed menu permits the path exactly when
every input belongs to the menu. Rejected steps can leave a suffix unchecked. -/
theorem permitted_fixed_iff (actions : List A) {s t : S} {path : List A}
    (run : m.endpoint s path = some t) :
    m.Permitted (fun _ => actions) s path ↔ ∀ a ∈ path, a ∈ actions := by
  induction path generalizing s with
  | nil => simp [Permitted]
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,h] at run
    | some c =>
      simp only [endpoint,h] at run
      simp [Permitted,h,ih run]

/-- A successful run from a reachable state uses only covered inputs. -/
theorem run_coveredBy {actions : S → List A}
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions s)
    {s : S} (reach : m.Reachable s) {path : List A} {out : Change S E}
    (run : m.runFrom s path = some out) : m.Permitted actions s path := by
  induction path generalizing s out with
  | nil => trivial
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some next =>
      cases tail : m.runFrom next.state rest with
      | none => simp [runFrom,step,tail] at run
      | some last =>
        refine ⟨covers s reach a next step,?_⟩
        intro c eq
        cases Option.some.inj (step.symm.trans eq)
        exact ih (.next reach step) tail

theorem run_covered {actions : List A}
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reach : m.Reachable s) {path : List A} {out : Change S E}
    (run : m.runFrom s path = some out) : ∀ a ∈ path, a ∈ actions := by
  have endState : m.endpoint s path = some out.state := by
    rw [endpoint_eq,run]
    rfl
  exact (m.permitted_fixed_iff actions endState).mp
    (m.run_coveredBy (actions := fun _ => actions) covers reach run)

theorem permitted_fixed_run (choices : List A) {s : S} {xs : List A} {out : Change S E}
    (run : m.runFrom s xs = some out) :
    m.Permitted (fun _ => choices) s xs ↔ xs ⊆ choices := by
  have finish : m.endpoint s xs = some out.state := by rw [endpoint_eq,run]; rfl
  rw [m.permitted_fixed_iff choices finish]
  exact ⟨fun h {_} => h _,fun h _ ha => h ha⟩

end Gamelib.System
