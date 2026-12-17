import Gamelib.Interaction.Focus.Mixed
import Gamelib.Interaction.Focus.Navigation

/-! Remove reserved boundary presses from mixed recordings without changing replay. -/

namespace Gamelib

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

private def atBoundary (keys : S → List K) (x : S × I) : PanelInput K P → Bool
  | .click _ => false
  | .key k => (p.focusScope plan x.1).contains x.2 && (keys x.1).contains k &&
      ((plan.moves x.1).step x.2 k).isNone

/-- Remove only the self-loops introduced by reserving navigation keys.
Recompute reservations after each retained input. Preserve a rejected input
and its entire unprocessed suffix. Supply the original plan. -/
def stripBoundary (keys : S → List K) (x : S × I) : List (PanelInput K P) → List (PanelInput K P)
  | [] => []
  | a :: rest =>
    if p.atBoundary plan keys x a then stripBoundary keys x rest
    else match p.mixedStep game plan x a with
      | none => a :: rest
      | some c => a :: stripBoundary keys c.state rest

theorem stripBoundary_sublist (keys : S → List K) (x : S × I) (path : List (PanelInput K P)) :
    (p.stripBoundary game plan keys x path).Sublist path := by
  induction path generalizing x with
  | nil => exact .slnil
  | cons a rest ih =>
    rw [stripBoundary]
    split
    · exact .cons _ (ih _)
    split
    · exact List.Sublist.refl _
    · exact .cons_cons _ (ih _)

theorem stripBoundary_idempotent (keys : S → List K) (x : S × I) (path : List (PanelInput K P)) :
    p.stripBoundary game plan keys x (p.stripBoundary game plan keys x path) =
      p.stripBoundary game plan keys x path := by
  induction path generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases h : p.atBoundary plan keys x a <;> cases step : p.mixedStep game plan x a <;>
      simp [stripBoundary,h,step,ih]

private theorem boundary_step (keys : S → List K) (x : S × I) (a : PanelInput K P) :
    p.mixedStep game (p.reserveNavigation plan keys) x a =
      if p.atBoundary plan keys x a then some ⟨x,[]⟩ else p.mixedStep game plan x a := by
  cases x with
  | mk s i =>
    cases a with
    | click c => rfl
    | key k =>
      simp [mixedStep,reserveNavigation_step,atBoundary,and_assoc]
      split <;> simp_all [Except.toOption]

/-- Replay the shortened recording on the original controller. This preserves
rejection, final game state, focus and the full ordered signal list. -/
theorem stripBoundary_replay (keys : S → List K) {start : I}
    {base guarded : System (S × I) (PanelInput K P) E}
    (original : p.mixedController game plan start = .ok base)
    (reserved : p.mixedController game (p.reserveNavigation plan keys) start = .ok guarded)
    (x : S × I) (path : List (PanelInput K P)) :
    base.runFrom x (p.stripBoundary game plan keys x path) = guarded.runFrom x path := by
  have steps (q : FocusPlan I S K A) (ui : System (S × I) (PanelInput K P) E)
      (built : p.mixedController game q start = .ok ui) : ui.step = p.mixedStep game q := by
    unfold mixedController at built
    cases h : p.controller game q start <;> rw [h] at built <;> cases built
    rfl
  have first := steps _ _ original
  have second := steps _ _ reserved
  induction path generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases h : p.atBoundary plan keys x a with
    | true =>
      simp [stripBoundary,h,System.runFrom,second,boundary_step,ih]
      cases guarded.runFrom x rest <;> rfl
    | false =>
      cases step : p.mixedStep game plan x a <;>
        simp [stripBoundary,h,step,System.runFrom,first,second,boundary_step,ih]

end Panel
end Gamelib
