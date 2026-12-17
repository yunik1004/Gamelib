import Gamelib.Interaction.Access.ActionArea
import Gamelib.Interaction.Binding

namespace Gamelib

/-- A pointer target and the required effect of activating it in the current state. -/
structure ActionProbe (I K A S E : Type) where
  widget : I
  control : K
  expected : A
  size : Point2
  accepts : Change S E → Bool := fun _ => true

inductive ActionIssue (S E : Type) where
  | noArea
  | rejected (area : Rect)
  | unexpected (area : Rect) (actual : Change S E)
  deriving Repr

namespace Panel
variable {I K A S E : Type} [DecidableEq I] [DecidableEq A]
  (p : Panel I S K A) (game : System S A E) (s : S) (q : ActionProbe I K A S E)

/-- Run the game step once after establishing that every point sends the same action. -/
def checkAction : Except (ActionIssue S E) (Rect × Change S E) :=
  match p.actionArea s q.widget q.control q.expected q.size with
  | none => .error .noArea
  | some area =>
    match game.step s q.expected with
    | none => .error (.rejected area)
    | some out =>
      if q.accepts out then .ok (area,out) else .error (.unexpected area out)

omit [DecidableEq A] in
theorem actionArea_step {area : Rect}
    (valid : p.ActionArea s q.widget q.control q.expected q.size area)
    {pt : Point2} (inside : area.contains pt) :
    (p.binding.controller game id).step s ⟨(),q.control,pt⟩ = game.step s q.expected := by
  obtain ⟨_,_,_,_,_,_,_,_,pass⟩ := valid
  exact congrArg (fun r => Option.bind r (game.step s)) (pass pt inside).2

theorem checkAction_spec :
    let valid := p.ActionArea s q.widget q.control q.expected q.size
    let runs := fun (area : Rect) (out : Option (Change S E)) =>
      game.step s q.expected = out ∧ ∀ pt, area.contains pt →
        (p.binding.controller game id).step s ⟨(),q.control,pt⟩ = out
    match p.checkAction game s q with
    | .error .noArea => ∀ area, ¬ valid area
    | .error (.rejected area) => valid area ∧ runs area none
    | .error (.unexpected area out) => valid area ∧ runs area (some out) ∧ q.accepts out = false
    | .ok (area,out) => valid area ∧ runs area (some out) ∧ q.accepts out := by
  have spec := p.actionArea_spec s q.widget q.control q.expected q.size
  unfold checkAction
  dsimp only
  cases h : p.actionArea s q.widget q.control q.expected q.size <;> rw [h] at spec
  · exact spec
  have replay := fun pt inside => p.actionArea_step game s q spec (pt := pt) inside
  cases step : game.step s q.expected <;> simp only [step] at replay
  · exact ⟨spec,rfl,replay⟩
  · rename_i out
    dsimp only
    by_cases ok : q.accepts out
    · rw [ite_eq_left ok]; exact ⟨spec,⟨rfl,replay⟩,ok⟩
    · rw [ite_eq_right ok]; exact ⟨spec,⟨rfl,replay⟩,by simpa using ok⟩

def ActionWorks : Prop :=
  (∃ area, p.ActionArea s q.widget q.control q.expected q.size area) ∧
  ∃ out, game.step s q.expected = some out ∧ q.accepts out

variable (probes : S → List (ActionProbe I K A S E))

/-- Report the first failing requirement in the supplied order. -/
def firstActionIssue : Option (ActionProbe I K A S E × ActionIssue S E) :=
  (probes s).findSome? fun test =>
    match p.checkAction game s test with
    | .error reason => some (test,reason)
    | .ok _ => none

theorem firstActionIssue_none_iff :
    p.firstActionIssue game s probes = none ↔ ∀ test ∈ probes s, p.ActionWorks game s test := by
  rw [firstActionIssue,List.findSome?_eq_none_iff]
  apply forall_congr'
  intro test
  apply forall_congr'
  intro _
  have spec := p.checkAction_spec game s test
  cases h : p.checkAction game s test <;> rw [h] at spec
  · rename_i err
    cases err with
    | noArea => simp [ActionWorks,spec]
    | rejected area => simp [ActionWorks,spec.2.1]
    | unexpected area out => simp [ActionWorks,spec.2.1.1,spec.2.2]
  · rename_i pair
    obtain ⟨area,out⟩ := pair
    exact iff_of_true rfl ⟨⟨area,spec.1⟩,out,spec.2.1.1,spec.2.2⟩

theorem firstActionIssue_some {test : ActionProbe I K A S E} {reason : ActionIssue S E}
    (hit : p.firstActionIssue game s probes = some (test,reason)) :
    ∃ before after, probes s = before ++ test :: after ∧
      (∀ earlier ∈ before, p.ActionWorks game s earlier) ∧
      p.checkAction game s test = .error reason := by
  obtain ⟨before,t,after,eq,fail,prior⟩ := List.findSome?_eq_some_iff.mp hit
  cases h : p.checkAction game s t with
  | ok => simp [h] at fail
  | error err =>
    simp [h] at fail
    obtain ⟨rfl,rfl⟩ := fail
    refine ⟨before,after,eq,?_,h⟩
    apply (p.firstActionIssue_none_iff game s (fun _ => before)).mp
    exact List.findSome?_eq_none_iff.mpr prior

end Panel
end Gamelib
