import Gamelib.Simulation.Dynamics.Inspection
import Gamelib.Verification.Reachability.Path

/-! Measure the last accepted transition and relate it to the original replay. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E)

variable {V : Type} (base : V) (score : S → A → Change S E → V)

/-- Pair the game state with the last accepted transition's score. The empty path scores base. -/
def measureSteps : System (S × V) A E where
  initial := (m.initial,base)
  step x a := (m.step x.1 a).map fun c => ⟨(c.state,score x.1 a c),c.signals⟩

theorem measureSteps_replay {path : List A} {out : Change (S × V) E}
    (h : (m.measureSteps base score).replay path = some out) :
    m.replay path = some ⟨out.state.1,out.signals⟩ := by
  suffices ∀ s, (m.measureSteps base score).runFrom s path = some out →
      m.runFrom s.1 path = some ⟨out.state.1,out.signals⟩ from this _ h
  clear h
  induction path generalizing out with
  | nil => intro s h; simp [runFrom] at h; subst out; rfl
  | cons a rest ih =>
    intro s h
    cases step : m.step s.1 a with
    | none => simp [runFrom,measureSteps,step] at h
    | some c =>
      let next := (c.state,score s.1 a c)
      have eq : (m.measureSteps base score).step s a = some ⟨next,c.signals⟩ := by simp [measureSteps,step,next]
      cases tail : (m.measureSteps base score).runFrom next rest with
      | none => simp [runFrom,eq,tail] at h
      | some last =>
        simp [runFrom,eq,tail] at h
        subst out
        have run : m.runFrom c.state rest = _ := ih _ tail
        simp [runFrom,step,run]

private theorem liftMeasured {path : List A} {out : Change S E}
    (h : m.replay path = some out) :
    ∃ b, (m.measureSteps base score).replay path = some ⟨(out.state,b),out.signals⟩ := by
  suffices ∀ s, m.runFrom s.1 path = some out →
      ∃ b, (m.measureSteps base score).runFrom s path = some ⟨(out.state,b),out.signals⟩ from
    this (m.initial,base) h
  clear h
  induction path generalizing out with
  | nil => intro s h; simp [runFrom] at h; subst out; exact ⟨s.2,rfl⟩
  | cons a rest ih =>
    intro s h
    cases step : m.step s.1 a with
    | none => simp [runFrom,step] at h
    | some c =>
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,step,tail] at h
      | some last =>
        simp [runFrom,step,tail] at h
        subst out
        obtain ⟨b,run⟩ := ih (c.state,score s.1 a c) tail
        have eq : (m.measureSteps base score).step s a =
            some ⟨(c.state,score s.1 a c),c.signals⟩ := by simp [measureSteps,step]
        exact ⟨b,by simp [runFrom,eq,run]⟩

theorem measureSteps_iff (actions path : List A) (goal : V → Bool) :
    (m.measureSteps base score).Reaches actions (fun x => goal x.2) path ↔
      (∀ a ∈ path, a ∈ actions) ∧ ((path = [] ∧ goal base) ∨ ∃ prior a before out,
        path = prior ++ [a] ∧ m.replay prior = some before ∧
        m.step before.state a = some out ∧ goal (score before.state a out)) := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨out,run,yes⟩
    rw [← List.reverse_reverse path] at run ⊢
    generalize revEq : path.reverse = rev at run ⊢
    cases rev with
    | nil =>
      simp [replay,runFrom] at run
      subst out
      exact Or.inl ⟨rfl,yes⟩
    | cons a rest =>
      right
      rw [List.reverse_cons,replay,run_append] at run
      cases first : (m.measureSteps base score).replay rest.reverse with
      | none => unfold replay at first; simp [first] at run
      | some before =>
        have original := m.measureSteps_replay base score first
        unfold replay at first
        cases step : m.step before.state.1 a with
        | none =>
          have eq : (m.measureSteps base score).step before.state a = none := by simp [measureSteps,step]
          simp [first,runFrom,eq] at run
        | some c =>
          have eq : (m.measureSteps base score).step before.state a =
              some ⟨(c.state,score before.state.1 a c),c.signals⟩ := by simp [measureSteps,step]
          simp [first,runFrom,eq] at run
          subst out
          exact ⟨rest.reverse,a,_,c,by simp,original,step,yes⟩
  · rintro (⟨rfl,yes⟩ | ⟨prior,a,before,out,rfl,first,step,yes⟩)
    · exact ⟨_,rfl,yes⟩
    obtain ⟨b,pre⟩ := m.liftMeasured base score first
    have eq : (m.measureSteps base score).step (before.state,b) a =
        some ⟨(out.state,score before.state a out),out.signals⟩ := by simp [measureSteps,step]
    unfold replay at pre ⊢
    exact ⟨⟨(out.state,score before.state a out),before.signals ++ out.signals⟩,by
      simp [run_append,pre,runFrom,eq],yes⟩

/-- The empty path takes the initial measurement. Otherwise score only the final step. -/
def StepScore (actions : List A) (value : V) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ((path = [] ∧ base = value) ∨ ∃ prior a before out,
    path = prior ++ [a] ∧ m.replay prior = some before ∧
    m.step before.state a = some out ∧ score before.state a out = value)

theorem stepScore_iff_inspectLast (actions : List A) (value : V) (path : List A) :
    m.StepScore base score actions value path ↔
      (∀ a ∈ path, a ∈ actions) ∧ m.inspectLast base score path = some value := by
  unfold StepScore
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨prior,a,before,out,rfl,run,step,rfl⟩)
    · rfl
    · simp [inspectLast_append,run,step]
  · intro hit
    rw [← List.reverse_reverse path] at hit ⊢
    generalize path.reverse = xs at hit ⊢
    cases xs with
    | nil => exact Or.inl ⟨rfl,Option.some.inj hit⟩
    | cons a rest =>
      rw [List.reverse_cons,inspectLast_append] at hit
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨before,run,out,step,eq⟩ := hit
      exact Or.inr ⟨rest.reverse,a,before,out,List.reverse_cons,run,step,eq⟩

end Gamelib.System
