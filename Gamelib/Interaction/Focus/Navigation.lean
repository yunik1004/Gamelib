import Gamelib.Core.Foundation.Lists
import Gamelib.Interaction.Focus.Basic

/-! Reserve movement keys at the edge of a menu. -/

namespace Gamelib

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

private def missingMoves (keys : S → List K) (s : S) : List (I × K) :=
  ((p.focusScope plan s).flatMap fun i => (keys s).filterMap fun k =>
    if ((plan.moves s).step i k).isNone then some (i,k) else none).eraseDups

private theorem mem_missingMoves (keys : S → List K) (s : S) (i : I) (k : K) :
    (i,k) ∈ p.missingMoves plan keys s ↔
      i ∈ p.focusScope plan s ∧ k ∈ keys s ∧ (plan.moves s).step i k = none := by
  simp [missingMoves]
  grind

/-- Consume navigation keys at menu boundaries. Fill missing moves with
self-loops on live widgets. Existing moves keep priority, including blocked ones. -/
def reserveNavigation (keys : S → List K) : FocusPlan I S K A :=
  {plan with moves := fun s => plan.moves s ++
    Transitions.selfLoops (p.missingMoves plan keys s)}

/-- Reserving keys neither introduces nor repairs duplicate transitions. -/
theorem reserveNavigation_deterministic (keys : S → List K) (s : S) :
    ((p.reserveNavigation plan keys).moves s).deterministic = (plan.moves s).deterministic := by
  have nd : (p.missingMoves plan keys s).Nodup := eraseDups_nodup _
  have disjoint (e : Edge I K) (mem : e ∈ plan.moves s) :
      (e.source,e.action) ∉ p.missingMoves plan keys s := by
    intro hit
    have missing := ((p.mem_missingMoves plan keys s _ _).mp hit).2.2
    exact (Transitions.step_eq_none_iff _ _ _).mp missing e mem rfl rfl
  simp [reserveNavigation,Transitions.selfLoops,Transitions.deterministic,Function.comp_def,List.nodup_append,nd]
  grind

theorem reserveNavigation_move (keys : S → List K) (s : S) (i : I) (k : K) :
    ((p.reserveNavigation plan keys).moves s).step i k =
      if i ∈ p.focusScope plan s ∧ k ∈ keys s ∧ (plan.moves s).step i k = none
      then some i else (plan.moves s).step i k := by
  simp only [reserveNavigation, Transitions.step_append, Transitions.step_selfLoops,
    mem_missingMoves]
  cases h : (plan.moves s).step i k <;> simp

/-- At a live boundary, a reserved key succeeds without running an action.
Every other input retains its original outcome, including errors. -/
theorem reserveNavigation_step (keys : S → List K) (s : S) (i : I) (k : K) :
    p.focusStep game (p.reserveNavigation plan keys) (s,i) k =
      if i ∈ p.focusScope plan s ∧ k ∈ keys s ∧ (plan.moves s).step i k = none
      then .ok ⟨(s,i),[]⟩ else p.focusStep game plan (s,i) k := by
  have scope (t : S) : p.focusScope (p.reserveNavigation plan keys) t = p.focusScope plan t := rfl
  have act : (p.reserveNavigation plan keys).activate = plan.activate := rfl
  have restore : (p.reserveNavigation plan keys).restore = plan.restore := rfl
  by_cases live : i ∈ p.focusScope plan s <;> by_cases reserved : k ∈ keys s <;>
    cases h : (plan.moves s).step i k <;>
    simp [focusStep,scope,act,restore,reserveNavigation_move,live,reserved,h]

/-- Any successful sequence of keys reserved on the starting screen
preserves game state and emits no signals. Focus may move. -/
theorem reserveNavigation_run (keys : S → List K) {start : I} {ui : System (S × I) K E}
    (built : p.controller game (p.reserveNavigation plan keys) start = .ok ui)
    {s : S} {i : I} {inputs : List K} {out : Change (S × I) E}
    (reserved : ∀ k ∈ inputs, k ∈ keys s)
    (run : ui.runFrom (s,i) inputs = some out) :
    out.state.1 = s ∧ out.signals = [] := by
  have safe (j : I) (k : K) (key : k ∈ keys s) (c : Change (S × I) E)
      (hit : ui.step (s,j) k = some c) : c.state.1 = s ∧ c.signals = [] := by
    rw [p.controller_step game _ built,reserveNavigation_step] at hit
    by_cases live : j ∈ p.focusScope plan s <;> cases h : (plan.moves s).step j k <;>
      simp [live,key,h,focusStep,Except.toOption] at hit <;> grind
  induction inputs generalizing i out with
  | nil => simp [System.runFrom] at run; subst out; simp
  | cons k ks ih =>
    simp only [System.runFrom,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at run
    obtain ⟨⟨⟨t,j⟩,es⟩,hit,tail,rest,rfl⟩ := run
    obtain ⟨rfl,rfl⟩ := safe i k (reserved k (by simp)) _ hit
    simpa using ih (fun x hx => reserved x (by simp [hx])) rest

end Panel
end Gamelib
