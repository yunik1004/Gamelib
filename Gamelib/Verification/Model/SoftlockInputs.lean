import Gamelib.Verification.Reachability.Permitted
import Gamelib.Verification.Model.Inputs
import Gamelib.Verification.Model.Softlock
import Gamelib.Verification.Model.System
import Gamelib.Simulation.Dynamics.Basic

/-! Reproduce a softlock with a shortest list of accepted inputs. -/

namespace Gamelib.System
variable {S A E : Type} [DecidableEq S] [Hashable S] (m : System S A E)

/-- Return a shortest recording that leaves no way to reach a goal using the
listed choices. Invalid graphs, unknown starts and playable models return none. -/
def softlockInputsBy (states : List S) (choices : S → List A) (goal : S → Bool) : Option (List A) := do
  let w ← (m.modelBy states choices).softlock m.initial goal
  m.inputsForPathBy choices m.initial w.path

theorem softlockInputsBy_isSome_iff (states : List S) (choices : S → List A) (goal : S → Bool) :
    (m.softlockInputsBy states choices goal).isSome ↔
      (m.modelBy states choices).playable? m.initial goal = some false := by
  rw [← Model.softlock_isSome_iff]
  unfold softlockInputsBy
  cases h : (m.modelBy states choices).softlock m.initial goal with
  | none => simp
  | some w =>
    obtain ⟨t,route,_⟩ := (m.modelBy states choices).softlock_follow h
    simp [m.inputsForPathBy_isSome states,route]

/-- The recording uses only listed choices. After replay, every accepted
continuation over those choices ends outside the goal. -/
theorem softlockInputsBy_sound {states : List S} {choices : S → List A} {xs : List A} {goal : S → Bool}
    (hit : m.softlockInputsBy states choices goal = some xs) :
    m.Permitted choices m.initial xs ∧ ∃ c, m.replay xs = some c ∧
      ∀ more, m.Permitted choices c.state more → ∀ d, m.runFrom c.state more = some d → goal d.state = false := by
  obtain ⟨w,found,inputs⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,path,miss⟩ := (m.modelBy states choices).softlock_follow found
  obtain ⟨sub,len,agree⟩ := m.inputsForPathBy_spec states inputs
  have endState := agree xs.length
  rw [List.take_length,len,List.take_length,path,endpoint_eq] at endState
  obtain ⟨c,run,rfl⟩ := Option.map_eq_some_iff.mp endState
  refine ⟨sub,c,run,fun more allowed d result => miss d.state ?_⟩
  exact (m.modelBy_path_iff_run states choices c.state d.state).mpr
    ⟨more,allowed,d.signals,result⟩

/-- No shorter accepted recording can remove every route to a goal. -/
theorem softlockInputsBy_minimal {states : List S} {choices : S → List A} {xs ys : List A} {goal : S → Bool}
    {c : Change S E} (hit : m.softlockInputsBy states choices goal = some xs)
    (sub : m.Permitted choices m.initial ys) (run : m.replay ys = some c)
    (miss : ∀ more, m.Permitted choices c.state more → ∀ d, m.runFrom c.state more = some d → goal d.state = false) :
    xs.length ≤ ys.length := by
  obtain ⟨w,found,inputs⟩ := Option.bind_eq_some_iff.mp hit
  have len := (m.inputsForPathBy_spec states inputs).2.1
  have finish : m.endpoint m.initial ys = some c.state := by
    rw [endpoint_eq,← replay,run]
    rfl
  obtain ⟨steps,path,size⟩ := m.follow_of_permitted_endpoint states sub finish
  rw [len,← size]
  apply (m.modelBy states choices).softlock_minimal found path
  intro t route
  obtain ⟨more,allowed,out,h⟩ := (m.modelBy_path_iff_run states choices c.state t).mp route
  exact miss more allowed ⟨t,out⟩ h

/-- Return a shortest recording that leaves no way to reach a goal using the
listed choices. Invalid graphs, unknown starts and playable models return none. -/
def softlockInputs (states : List S) (choices : List A) (goal : S → Bool) : Option (List A) :=
  m.softlockInputsBy states (fun _ => choices) goal

theorem softlockInputs_isSome_iff (states : List S) (choices : List A) (goal : S → Bool) :
    (m.softlockInputs states choices goal).isSome ↔
      (m.model states choices).playable? m.initial goal = some false :=
  m.softlockInputsBy_isSome_iff states (fun _ => choices) goal

theorem softlockInputs_sound {states : List S} {choices xs : List A} {goal : S → Bool}
    (hit : m.softlockInputs states choices goal = some xs) :
    xs ⊆ choices ∧ ∃ c, m.replay xs = some c ∧
      ∀ more ⊆ choices, ∀ d, m.runFrom c.state more = some d → goal d.state = false := by
  obtain ⟨allowed,c,run,miss⟩ := m.softlockInputsBy_sound (choices := fun _ => choices) hit
  exact ⟨(m.permitted_fixed_run choices run).mp allowed,c,run,fun more sub =>
    miss more (m.permitted_fixed choices (fun _ ha => sub ha))⟩

theorem softlockInputs_minimal {states : List S} {choices xs ys : List A} {goal : S → Bool}
    {c : Change S E} (hit : m.softlockInputs states choices goal = some xs)
    (sub : ys ⊆ choices) (run : m.replay ys = some c)
    (miss : ∀ more ⊆ choices, ∀ d, m.runFrom c.state more = some d → goal d.state = false) :
    xs.length ≤ ys.length := by
  apply m.softlockInputsBy_minimal (choices := fun _ => choices) hit
    ((m.permitted_fixed_run choices run).mpr sub) run
  intro more allowed d result
  exact miss more ((m.permitted_fixed_run choices result).mp allowed) d result

end Gamelib.System
