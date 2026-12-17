import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Core.Threshold.Changes
import Gamelib.Presentation.CueCompletion.Timing

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

variable (start through : Nat)

private theorem timing_flat (fixed : Timeline Nat (Cue E C I)) (a b k : Nat)
    (ak : a ≤ k) (kb : k ≤ b)
    (eq : plan.latestCompletionWithin start through a fixed =
      plan.latestCompletionWithin start through b fixed) :
    plan.latestCompletionWithin start through k fixed =
      plan.latestCompletionWithin start through a fixed := by
  have ha := plan.latestCompletionWithin_spec start through a fixed
  have hb := plan.latestCompletionWithin_spec start through b fixed
  have hk := plan.latestCompletionWithin_spec start through k fixed
  rw [← eq] at hb
  cases left : plan.latestCompletionWithin start through a fixed <;> rw [left] at ha hb
  · simp only [latestCompletionWithin,ite_eq_left ha]
  · have no : ¬ plan.canCompleteWithin start through k fixed :=
      fun ok => hb (plan.canCompleteWithin_mono through fixed (Nat.le_refl _) kb ok)
    cases mid : plan.latestCompletionWithin start through k fixed <;> rw [mid] at hk
    · exact False.elim (no ((plan.canCompleteWithin_iff _ _ _ _).mpr
        ⟨[],by simpa using hk,by simp,by simp⟩))
    · obtain ⟨_,lo,_,_,_,_,_,last,_⟩ := hk
      exact False.elim (no ((last start).mpr lo))
  · rename_i t xs
    obtain ⟨missing,lo,_,hit,_,_,_,first,_⟩ := ha
    obtain ⟨_,_,_,_,_,_,_,last,_⟩ := hb
    have feasible := plan.canCompleteWithin_mono through fixed (Nat.le_refl _) ak
      ((first t).mpr (Nat.le_refl _))
    cases mid : plan.latestCompletionWithin start through k fixed <;> rw [mid] at hk
    · exact False.elim (missing hk)
    · exact False.elim (hk (plan.canCompleteWithin_mono through fixed lo (Nat.le_refl _) feasible))
    · rename_i u ys
      obtain ⟨_,_,_,found,_,_,_,middle,_⟩ := hk
      have tu := (middle t).mp feasible
      have ut := (last u).mp (plan.canCompleteWithin_mono through fixed (Nat.le_refl _) kb
        ((middle u).mpr (Nat.le_refl _)))
      cases Nat.le_antisymm tu ut
      rw [hit] at found
      cases found
      rfl

/-- Report budget zero and each increase that changes the latest feasible schedule.
The total unmet count bounds the useful budget. -/
def completionCurve (fixed : Timeline Nat (Cue E C I)) :=
  Threshold.changePoints (fun n => plan.latestCompletionWithin start through n fixed)
    (plan.unmetCount fixed)

theorem completionCurve_spec (fixed : Timeline Nat (Cue E C I)) :
    (plan.completionCurve start through fixed).Pairwise (fun x y => x.1 < y.1) ∧
    ∀ n v, (n,v) ∈ plan.completionCurve start through fixed ↔
      n ≤ (plan.rules.map fun r => r.count.first - fixed.countP r.accepts).sum ∧
      v = plan.latestCompletionWithin start through n fixed ∧
      (n = 0 ∨ plan.latestCompletionWithin start through (n-1) fixed ≠
        plan.latestCompletionWithin start through n fixed) :=
  Threshold.changePoints_spec _ (plan.timing_flat start through fixed) _

end Gamelib.CuePlan
