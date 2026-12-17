import Gamelib.Core.Probability.Expectation
import Gamelib.Verification.Model.Basic

/-! Positive-weight transitions, absorbing states and invariant probability laws. -/

namespace Gamelib

/-- A transition distribution for each state and a finite list for table-based solvers. -/
structure Chain (S : Type) where
  states : List S
  step : S → Distribution S

namespace Chain

variable {S : Type} (c : Chain S)

/-- Keep each positive-weight destination in input order, including repeated entries. -/
def support : Model S :=
  ⟨c.states,fun s => (c.step s).entries.filterMap fun (t,w) => if w > 0 then some t else none⟩

/-- Freeze the first state that passes the stop test, including at tick zero. -/
def absorb (stop : S → Bool) : Chain S :=
  ⟨c.states,fun s => if stop s then .certain s else c.step s⟩

theorem absorb_step (stop : S → Bool) (s : S) :
    (c.absorb stop).step s = if stop s then .certain s else c.step s := rfl

variable [DecidableEq S]

/-- A valid support lists each state once and contains every positive-weight destination. -/
theorem support_valid_iff :
    c.support.valid = true ↔ c.states.Nodup ∧
      ∀ s ∈ c.states, ∀ t w, (t,w) ∈ (c.step s).entries → 0 < w → t ∈ c.states := by
  rw [Model.valid_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h s hs t w entry pos
    exact h s hs t (List.mem_filterMap.mpr ⟨(t,w),entry,by simp [pos]⟩)
  · intro h s hs t ht
    obtain ⟨⟨u,w⟩,entry,hit⟩ := List.mem_filterMap.mp ht
    change (if w > 0 then some u else none) = some t at hit
    split at hit
    · exact Option.some.inj hit ▸ h s hs u w entry (by assumption)
    · contradiction

/-- Total probability of moving from s to t in one step. -/
def transition (s t : S) := (c.step s).probability (· == t)

/-- Check support, nonnegative weights, unit mass and one-step balance on the listed states. -/
def invariantLaw (weight : S → Rat) :=
  c.support.valid && c.states.all (fun s => 0 ≤ weight s) &&
  ((c.states.map weight).sum == 1) && c.states.all fun t =>
    (c.states.map fun s => weight s * c.transition s t).sum == weight t

theorem invariantLaw_iff (w : S → Rat) :
    c.invariantLaw w ↔ c.support.valid ∧ (∀ s ∈ c.states, 0 ≤ w s) ∧
      (c.states.map w).sum = 1 ∧ ∀ t ∈ c.states,
        (c.states.map fun s => w s * c.transition s t).sum = w t := by
  simp [invariantLaw,and_assoc]

end Chain
end Gamelib
