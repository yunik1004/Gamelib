import Gamelib.Core.Threshold.Intervals
import Gamelib.Time.Schedule.Window

/-! Combine cut rules and find the first valid tick in an inclusive range. -/

namespace Gamelib

/-- A cut test with an explicit list of ticks after which success may reset.
Between resets, a later cut preserves success. -/
structure TransitionRule where
  test : Nat → Bool
  breaks : List Nat
  mono : ∀ a b, a ≤ b → (∀ n ∈ breaks, n < a ↔ n < b) → test a → test b

namespace TransitionRule

/-- Allow a transition in any listed half-open window. -/
def during (allowed : List Window) : TransitionRule where
  test t := allowed.any (·.active t)
  breaks := allowed.map (fun w => w.stop-1)
  mono := by
    intro a b le stable ok
    obtain ⟨w,mem,on⟩ := List.any_eq_true.mp ok
    have same := stable _ (List.mem_map.mpr ⟨w,mem,rfl⟩)
    apply List.any_eq_true.mpr
    refine ⟨w,mem,?_⟩
    simp [Window.active] at on ⊢
    omega

theorem during_iff (allowed : List Window) (t : Nat) :
    (during allowed).test t ↔ ∃ w ∈ allowed, w.start ≤ t ∧ t < w.stop := by
  simp [during,Window.active]

/-- Require every rule at the same cut. Rules can use different resource
types, prices and rolling widths, with a common tick unit. -/
def all (rules : List TransitionRule) : TransitionRule where
  test t := rules.all (fun r => r.test t)
  breaks := rules.flatMap TransitionRule.breaks
  mono := by
    intro a b le stable ok
    apply List.all_eq_true.mpr
    intro r mem
    exact r.mono a b le (fun n hn => stable n (List.mem_flatMap.mpr ⟨r,mem,hn⟩))
      (List.all_eq_true.mp ok r mem)

theorem all_iff (rules : List TransitionRule) (t : Nat) :
    (all rules).test t ↔ ∀ r ∈ rules, r.test t := List.all_eq_true

/-- Search an inclusive range. An empty range has no solution. -/
def earliest? (rule : TransitionRule) (lo hi : Nat) :=
  Threshold.firstBetween? rule.test lo hi rule.breaks

theorem earliest_spec (rule : TransitionRule) (lo hi : Nat) :
    match rule.earliest? lo hi with
    | none => ∀ k, lo ≤ k → k ≤ hi → ¬ rule.test k
    | some n => lo ≤ n ∧ n ≤ hi ∧ rule.test n ∧
        ∀ k, lo ≤ k → k ≤ hi → rule.test k → n ≤ k :=
  Threshold.firstBetween_spec rule.test (fun n => rule.test n) (fun _ => Iff.rfl)
    lo hi rule.breaks (fun a b _ le _ => rule.mono a b le)

end TransitionRule
end Gamelib
