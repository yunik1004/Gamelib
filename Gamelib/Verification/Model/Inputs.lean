import Gamelib.Verification.Reachability.Permitted
import Gamelib.Verification.Model.System
import Gamelib.Verification.Model.Shortest
import Gamelib.Simulation.Dynamics.Basic

/-! Recover accepted inputs from state paths, including intermediate states. -/

namespace Gamelib.System
variable {S A E : Type} [DecidableEq S] (m : System S A E)

private def inputTo (choices : S → List A) (s t : S) :=
  (choices s).find? fun a => (m.step s a).map Change.state == some t

private theorem inputTo_iff (states : List S) (choices : S → List A) (s t : S) :
    (m.inputTo choices s t).isSome ↔ t ∈ (m.modelBy states choices).next s := by
  simp [inputTo,List.find?_isSome,modelBy,model,List.mem_filterMap]

private def collectInputs (choices : S → List A) (rev : List A) (s : S) : List S → Option (List A)
  | [] => some rev.reverse
  | t::ts =>
    match m.inputTo choices s t with
    | none => none
    | some a => collectInputs choices (a::rev) t ts

/-- Choose the first listed input that reaches each successive state. The path
omits the start. An impossible edge fails the whole request. -/
def inputsForPathBy (choices : S → List A) (start : S) (steps : List S) :=
  m.collectInputs choices [] start steps

private theorem collectInputs_eq (choices : S → List A) (rev : List A) (s : S) (steps : List S) :
    m.collectInputs choices rev s steps =
      (m.inputsForPathBy choices s steps).map (rev.reverse ++ ·) := by
  induction steps generalizing rev s with
  | nil => simp [inputsForPathBy,collectInputs]
  | cons t ts ih =>
    unfold inputsForPathBy
    cases h : m.inputTo choices s t with
    | none => simp [collectInputs,h]
    | some a =>
      simp only [collectInputs,h]
      rw [ih,ih [a]]
      cases m.inputsForPathBy choices t ts <;> simp

private theorem inputs_cons (choices : S → List A) (s t : S) (ts : List S) :
    m.inputsForPathBy choices s (t::ts) =
      (m.inputTo choices s t).bind fun a => (m.inputsForPathBy choices t ts).map (a :: ·) := by
  unfold inputsForPathBy
  cases h : m.inputTo choices s t <;> simp [collectInputs,h]
  rw [m.collectInputs_eq choices [_]]
  simp [inputsForPathBy]

theorem inputsForPathBy_isSome (states : List S) (choices : S → List A) (s : S) (steps : List S) :
    (m.inputsForPathBy choices s steps).isSome ↔
      ((m.modelBy states choices).follow s steps).isSome := by
  induction steps generalizing s with
  | nil => simp [inputsForPathBy,collectInputs,Model.follow]
  | cons t ts ih =>
    rw [inputs_cons,Model.follow]
    have eq := m.inputTo_iff states choices s t
    cases h : m.inputTo choices s t <;> simp [h] at eq <;> simp [eq,ih]

/-- Replaying any prefix reaches exactly the requested intermediate state. -/
theorem inputsForPathBy_spec (states : List S) {choices : S → List A} {xs : List A} {s : S} {steps : List S}
    (hit : m.inputsForPathBy choices s steps = some xs) :
    m.Permitted choices s xs ∧ xs.length = steps.length ∧
      ∀ n, m.endpoint s (xs.take n) = (m.modelBy states choices).follow s (steps.take n) := by
  induction steps generalizing xs s with
  | nil =>
    simp [inputsForPathBy,collectInputs] at hit
    subst xs
    simp [endpoint,Model.follow,Permitted]
  | cons t ts ih =>
    rw [inputs_cons,Option.bind_eq_some_iff] at hit
    obtain ⟨a,found,rest⟩ := hit
    obtain ⟨ys,tail,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨sub,len,replay⟩ := ih tail
    have edge := (m.inputTo_iff states choices s t).mp (by simp [found])
    unfold inputTo at found
    have step := List.find?_some found
    cases h : m.step s a with
    | none => simp [h] at step
    | some c =>
      simp [h] at step
      subst t
      refine ⟨⟨List.mem_of_find?_eq_some found,by simp [h,sub]⟩,by simp [len],?_⟩
      intro n
      cases n <;> simp [endpoint,h,Model.follow,edge,replay]

/-- Each successful input contributes exactly one edge to the state path. -/
theorem follow_of_permitted_endpoint (states : List S) {choices : S → List A} {xs : List A} {s t : S}
    (sub : m.Permitted choices s xs) (run : m.endpoint s xs = some t) :
    ∃ steps, (m.modelBy states choices).follow s steps = some t ∧ steps.length = xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨[],run,rfl⟩
  | cons a xs ih =>
    obtain ⟨ha,sub⟩ := sub
    cases h : m.step s a with
    | none => simp [endpoint,h] at run
    | some c =>
      simp [endpoint,h] at run
      obtain ⟨steps,path,len⟩ := ih (sub c h) run
      have edge := (m.mem_modelBy_next states choices s c.state).mpr ⟨a,ha,c.signals,h⟩
      exact ⟨c.state::steps,by simp [Model.follow,edge,path],by simp [len]⟩

def inputsForPath (choices : List A) (start : S) (steps : List S) :=
  m.inputsForPathBy (fun _ => choices) start steps

theorem inputsForPath_isSome (states : List S) (choices : List A) (s : S) (steps : List S) :
    (m.inputsForPath choices s steps).isSome ↔
      ((m.model states choices).follow s steps).isSome :=
  m.inputsForPathBy_isSome states (fun _ => choices) s steps

theorem inputsForPath_spec (states : List S) {choices xs : List A} {s : S} {steps : List S}
    (hit : m.inputsForPath choices s steps = some xs) :
    xs ⊆ choices ∧ xs.length = steps.length ∧
      ∀ n, m.endpoint s (xs.take n) = (m.model states choices).follow s (steps.take n) := by
  obtain ⟨allowed,len,agree⟩ := m.inputsForPathBy_spec states
    (choices := fun _ => choices) hit
  have ok := (m.inputsForPath_isSome states choices s steps).mp (by simp [hit])
  obtain ⟨t,path⟩ := Option.isSome_iff_exists.mp ok
  rw [← m.modelBy_fixed states choices] at path
  have run := agree xs.length
  rw [List.take_length,len,List.take_length,path] at run
  exact ⟨fun {a} => (m.permitted_fixed_iff choices run).mp allowed a,len,agree⟩

theorem follow_of_endpoint (states : List S) {choices xs : List A} {s t : S}
    (sub : xs ⊆ choices) (run : m.endpoint s xs = some t) :
    ∃ steps, (m.model states choices).follow s steps = some t ∧ steps.length = xs.length :=
  m.follow_of_permitted_endpoint states
    (m.permitted_fixed choices (fun _ ha => sub ha)) run

end Gamelib.System
