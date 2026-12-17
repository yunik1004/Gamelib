import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Foundation.Types
import Gamelib.Time.Capacity.Peak.Score
import Gamelib.Time.Preparation.Bookings
import Gamelib.Time.Preparation.Demand

namespace Gamelib

namespace TransitionRule

namespace Resources
variable {I K : Type} (use : Resources K) (owner : I)
variable [DecidableEq I]

variable [DecidableEq K] (scene : List (Booking I K))
  (duration : Interval Nat)

variable (cost : K → Nat)

/-- A realized peak with distinct keys in booking order. -/
structure Peak (K : Type) where
  elapsed : Nat
  tick : Nat
  keys : List K
  load : Nat
  deriving Repr, DecidableEq

private def Peak.choose (a b : Peak K) :=
  if a.load > b.load ∨ (a.load = b.load ∧ a.tick ≤ b.tick) then a else b

omit [DecidableEq K] in
private theorem Peak.choose_spec (a b : Peak K) :
    (a.choose b = a ∨ a.choose b = b) ∧
    (a.choose b).load = max a.load b.load ∧
    (a.load = (a.choose b).load → (a.choose b).tick ≤ a.tick) ∧
    (b.load = (a.choose b).load → (a.choose b).tick ≤ b.tick) := by
  unfold choose
  split <;> constructor
  · exact .inl rfl
  · omega
  · exact .inr rfl
  · omega

private def peakFor (p : Plan) (d : Nat) : Peak K :=
  let bs := scene ++ use.bookings owner p d
  let t := Capacity.peakTimeBy owner bs (Capacity.mk 0 cost).sharedLoad
  let keys := (Capacity.activeAt owner bs t).eraseDups
  ⟨d,t,keys,(keys.map cost).sum⟩

/-- Earliest tick attaining the worst load. Prefer the shortest duration
when both endpoint schedules attain that load at the same tick. -/
def peakReport (p : Plan) : Peak K :=
  let peaks := duration.mapEndpoints (use.peakFor owner scene cost p)
  peaks.1.choose peaks.2

theorem peakReport_spec (p : Plan) (ready : p.request + duration.last ≤ p.cut) :
    let report := use.peakReport owner scene duration cost p
    let active := fun d t => Capacity.activeAt owner (scene ++ use.bookings owner p d) t
    duration.contains report.elapsed ∧
    report.keys = (active report.elapsed report.tick).eraseDups ∧ report.keys.Nodup ∧
    report.load = (report.keys.map cost).sum ∧
    report.load = use.requiredLimit owner scene duration cost p ∧
    ∀ d, duration.contains d → ∀ t,
      let load := (Capacity.mk 0 cost).sharedLoad (active d t)
      load ≤ report.load ∧ (load = report.load → report.tick ≤ t) := by
  let atDuration := use.peakFor owner scene cost p
  let report := use.peakReport owner scene duration cost p
  obtain ⟨which,high,left,right⟩ :=
    Peak.choose_spec (atDuration duration.first) (atDuration duration.last)
  have ord := duration.ordered
  refine ⟨?_,?_,?_,?_,high,?_⟩
  · rcases which with h|h <;> simp only [peakReport,Interval.mapEndpoints] <;> rw [h]
    · exact ⟨Nat.le_refl _,ord⟩
    · exact ⟨ord,Nat.le_refl _⟩
  · rcases which with h|h <;> simp only [peakReport,Interval.mapEndpoints] <;> rw [h] <;> rfl
  · rcases which with h|h <;> simp only [peakReport,Interval.mapEndpoints] <;> rw [h] <;> exact eraseDups_nodup _
  · rcases which with h|h <;> simp only [peakReport,Interval.mapEndpoints] <;> rw [h] <;> rfl
  · intro d inside t
    have bound (e : Nat) (le : (atDuration e).load ≤ report.load)
        (first : (atDuration e).load = report.load → report.tick ≤ (atDuration e).tick) :
        let load := (Capacity.mk 0 cost).sharedLoad
          (Capacity.activeAt owner (scene ++ use.bookings owner p e) t)
        load ≤ report.load ∧ (load = report.load → report.tick ≤ t) := by
      obtain ⟨upper,earliest⟩ := Capacity.peakBy_spec owner (scene ++ use.bookings owner p e)
        (Capacity.mk 0 cost).sharedLoad t
      refine ⟨Nat.le_trans upper le,fun eq => ?_⟩
      have same := Nat.le_antisymm le (eq ▸ upper)
      exact Nat.le_trans (first same) (earliest (eq.trans same.symm))
    dsimp only
    rcases use.active_endpoint owner scene duration p ready d inside t with h|h <;> dsimp only at h
    · rw [h]
      exact bound _ (high.symm ▸ Nat.le_max_left _ _) left
    · rw [h]
      exact bound _ (high.symm ▸ Nat.le_max_right _ _) right

end Resources
end TransitionRule
end Gamelib
