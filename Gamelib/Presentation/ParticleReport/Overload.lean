import Gamelib.Core.Foundation.Sum
import Gamelib.Presentation.ParticlePlayback
import Gamelib.Presentation.ParticlePeak
import Gamelib.Presentation.ParticleReport.Contributions

namespace Gamelib.Particle

variable {E I : Type}

variable (w : Window) (markers : Timeline Nat E) (templates : E → List (Emitter I))
  (cost : I → Nat)

/-- Evidence for a failed pool budget. -/
structure Overload (E I : Type) where
  tick : Nat
  contributions : List (Contribution E I)
  deriving Repr, DecidableEq

def Overload.load (r : Overload E I) := sumBy Contribution.load r.contributions

def loopOverloadReport (limit : Nat) :=
  (firstLoopOverload w markers templates cost limit).map fun t =>
    Overload.mk t (loopContributions w markers templates cost t)

theorem loopOverloadReport_spec (limit : Nat) :
    match loopOverloadReport w markers templates cost limit with
    | none => ∀ t, loopLoadAt w markers templates cost t ≤ limit
    | some r => limit < r.load ∧ r.load = loopLoadAt w markers templates cost r.tick ∧
        (∀ row ∈ r.contributions, 0 < row.load) ∧
        ∀ u < r.tick, loopLoadAt w markers templates cost u ≤ limit := by
  have h := firstLoopOverload_spec w markers templates cost limit
  unfold loopOverloadReport
  cases hit : firstLoopOverload w markers templates cost limit with
  | none => rw [hit] at h; exact h
  | some t =>
    rw [hit] at h
    have eq := loopContributions_sum w markers templates cost t
    exact ⟨Nat.lt_of_lt_of_eq h.1 eq.symm,eq,loopContributions_positive w markers templates cost t,h.2⟩

/-- Report the first excess with an exclusive emission cutoff. -/
def loopOverloadReportUntil (cut limit : Nat) :=
  (firstLoopOverloadUntil w markers templates cost cut limit).map fun t =>
    Overload.mk t (loopContributions w markers templates cost t)

theorem loopOverloadReportUntil_spec (cut limit : Nat) :
    match loopOverloadReportUntil w markers templates cost cut limit with
    | none => ∀ t, loopLoadAt w markers templates cost t cut ≤ limit
    | some r => r.tick < cut ∧ limit < r.load ∧ r.load = loopLoadAt w markers templates cost r.tick cut ∧
        (∀ row ∈ r.contributions, 0 < row.load) ∧
        ∀ u < r.tick, loopLoadAt w markers templates cost u cut ≤ limit := by
  have h := firstLoopOverloadUntil_spec w markers templates cost cut limit
  unfold loopOverloadReportUntil
  cases hit : firstLoopOverloadUntil w markers templates cost cut limit with
  | none => rw [hit] at h; exact h
  | some t =>
    rw [hit] at h
    have eq := (loopContributions_sum w markers templates cost t).trans
      (loopLoadAt_before_cut w markers templates cost h.1).symm
    exact ⟨h.1,Nat.lt_of_lt_of_eq h.2.1 eq.symm,eq,loopContributions_positive w markers templates cost t,
      h.2.2⟩

-- A window can start after the cutoff. At that point only expirations remain.
private def firstIn (span : Window) (limit cut : Nat) : Option Nat :=
  if h : span.start < cut then
    firstLoopOverloadIn w markers templates cost
      ⟨span.start,min span.stop cut,Nat.lt_min.mpr ⟨span.ordered,h⟩⟩ limit
  else if limit < loopLoadAt w markers templates cost span.start cut then some span.start
  else none

private theorem firstIn_spec (span : Window) (limit cut : Nat) :
    match firstIn w markers templates cost span limit cut with
    | none => ∀ t, span.start ≤ t → t < span.stop → loopLoadAt w markers templates cost t cut ≤ limit
    | some t => span.start ≤ t ∧ t < span.stop ∧ limit < loopLoadAt w markers templates cost t cut ∧
        ∀ u, span.start ≤ u → u < t → loopLoadAt w markers templates cost u cut ≤ limit := by
  unfold firstIn
  by_cases h : span.start < cut
  · rw [dite_eq_left h]
    let live : Window := ⟨span.start,min span.stop cut,Nat.lt_min.mpr ⟨span.ordered,h⟩⟩
    have spec := firstLoopOverloadIn_spec w markers templates cost live limit
    cases hit : firstLoopOverloadIn w markers templates cost live limit <;> rw [hit] at spec
    · intro t lo hi
      by_cases early : t < cut
      · rw [loopLoadAt_before_cut _ _ _ _ early]
        exact spec t lo (Nat.lt_min.mpr ⟨hi,early⟩)
      have bound := loopLoadAt_tail w markers templates cost
        (show cut ≤ cut-1+1 by omega) (show cut-1 ≤ t by omega)
      rw [loopLoadAt_before_cut _ _ _ _ (show cut-1 < cut by omega)] at bound
      exact Nat.le_trans bound (spec (cut-1) (show span.start ≤ cut-1 by omega)
        (Nat.lt_min.mpr ⟨by omega,by omega⟩))
    · obtain ⟨lo,hi,excess,prior⟩ := spec
      obtain ⟨stop,early⟩ := Nat.lt_min.mp hi
      refine ⟨lo,stop,?_,?_⟩
      · rwa [loopLoadAt_before_cut _ _ _ _ early]
      · intro u start lt
        rw [loopLoadAt_before_cut _ _ _ _ (Nat.lt_trans lt early)]
        exact prior u start lt
  · rw [dite_eq_right h]
    by_cases excess : limit < loopLoadAt w markers templates cost span.start cut
    · rw [ite_eq_left excess]
      exact ⟨Nat.le_refl _,span.ordered,excess,fun _ le lt => (Nat.not_lt_of_ge le lt).elim⟩
    · rw [ite_eq_right excess]
      intro t le _
      exact Nat.le_trans (loopLoadAt_tail w markers templates cost
        (show cut ≤ span.start+1 by omega) le) (Nat.le_of_not_lt excess)

/-- First strict excess in a half-open observation window. Births stop before
`cut`, which defaults to the end of the window. Earlier particles remain live. -/
def loopOverloadReportIn (span : Window) (limit : Nat) (cut : Nat := span.stop) :=
  (firstIn w markers templates cost span limit cut).map fun t =>
    Overload.mk t (loopContributionsUntil w markers templates cost t cut)

theorem loopOverloadReportIn_spec (span : Window) (limit : Nat) (cut : Nat := span.stop) :
    match loopOverloadReportIn w markers templates cost span limit cut with
    | none => ∀ t, span.active t → loopLoadAt w markers templates cost t cut ≤ limit
    | some r => span.active r.tick ∧ limit < r.load ∧
        r.load = loopLoadAt w markers templates cost r.tick cut ∧
        r.contributions = loopContributionsUntil w markers templates cost r.tick cut ∧
        ∀ u, span.active u → u < r.tick → loopLoadAt w markers templates cost u cut ≤ limit := by
  have spec := firstIn_spec w markers templates cost span limit cut
  unfold loopOverloadReportIn
  cases hit : firstIn w markers templates cost span limit cut <;> rw [hit] at spec
  · intro t active
    simp [Window.active] at active
    exact spec t active.1 active.2
  · rename_i t
    obtain ⟨lo,hi,excess,prior⟩ := spec
    have eq := loopContributionsUntil_sum w markers templates cost t cut
    refine ⟨by simp [Window.active,lo,hi],Nat.lt_of_lt_of_eq excess eq.symm,eq,rfl,?_⟩
    intro u active lt
    simp [Window.active] at active
    exact prior u active.1 lt

/-- Without an earlier cutoff the report uses the same tick and contributions
as the unrestricted loop sampled in this window. -/
theorem loopOverloadReportIn_eq (span : Window) (limit : Nat) :
    loopOverloadReportIn w markers templates cost span limit =
      (firstLoopOverloadIn w markers templates cost span limit).map fun t =>
        Overload.mk t (loopContributions w markers templates cost t) := by
  have spec := firstLoopOverloadIn_spec w markers templates cost span limit
  unfold loopOverloadReportIn firstIn
  simp only [dite_eq_left span.ordered,Nat.min_self]
  cases hit : firstLoopOverloadIn w markers templates cost span limit with
  | none => rfl
  | some t =>
    rw [hit] at spec
    simp [loopContributionsUntil_before_cut _ _ _ _ spec.2.1]

end Gamelib.Particle
