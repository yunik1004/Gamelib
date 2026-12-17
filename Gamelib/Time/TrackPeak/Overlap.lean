import Gamelib.Core.Threshold.Basic
import Gamelib.Time.Pulse.Overlap
import Gamelib.Time.TrackPeak.Load

namespace Gamelib
namespace Cadence.Mix
variable {K : Type} (mix : Mix K)

/-- Upper bound on the number of offset combinations for all subsets of
tracks that might overlap, independent of the common period. -/
def overlapCount := Cycle.Pulse.subsetCount mix.extras

/-- Find a peak by enumerating overlapping pulse offsets. The cost can grow exponentially
with the track count. Use this when the common period has many more starts. -/
def peakTickByOverlap :=
  let times := (Cycle.Pulse.overlaps mix.extras).map fun e => e.1.nextTick mix.settled
  (0 :: times).maxOn mix.demand (by simp)

theorem peakTickByOverlap_spec (t : Nat) : mix.demand t ≤ mix.demand mix.peakTickByOverlap := by
  obtain ⟨c,m,_⟩ := (Cycle.Pulse.overlaps_spec mix.extras t).2
  let u := c.nextTick mix.settled
  have occurs := (c.occurs_iff u).mpr ⟨c.before mix.settled,rfl⟩
  have bound : Cycle.Pulse.concurrent mix.extras t ≤ Cycle.Pulse.concurrent mix.extras u :=
    (Cycle.Pulse.overlaps_spec mix.extras u).1 _ m occurs
  have ready : mix.settled ≤ u := (c.nextTick_spec mix.settled).1
  have mem : u ∈ 0 :: (Cycle.Pulse.overlaps mix.extras).map fun e => e.1.nextTick mix.settled :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem m)
  apply Nat.le_trans _ (List.le_apply_maxOn_of_mem (f := mix.demand) mem)
  rw [mix.decomposition t,mix.decomposition u]
  exact Nat.add_le_add (mix.baseline_le (.inr ready)) bound

private def subsetAt (target : Nat) (e : Cycle × Nat) : Option Nat :=
  let test := fun i => decide (target ≤ mix.baseline (e.1.due i) + e.2)
  if test (e.1.before mix.settled) then some (e.1.due (Threshold.least test (e.1.before mix.settled))) else none

private theorem subsetAt_spec (target : Nat) (e : Cycle × Nat) :
    match mix.subsetAt target e with
    | none => ∀ i, mix.baseline (e.1.due i) + e.2 < target
    | some t => e.1.Occurs t ∧ target ≤ mix.baseline t + e.2 ∧
        ∀ i, target ≤ mix.baseline (e.1.due i) + e.2 → t ≤ e.1.due i := by
  let test := fun i => decide (target ≤ mix.baseline (e.1.due i) + e.2)
  have mono {i j : Nat} (le : i ≤ j) : e.1.due i ≤ e.1.due j :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  unfold subsetAt
  dsimp only
  by_cases ok : test (e.1.before mix.settled)
  · rw [ite_eq_left ok]
    have spec := Threshold.least_spec test
      (fun i => target ≤ mix.baseline (e.1.due i) + e.2)
      (fun _ => decide_eq_true_iff)
      (fun hit le => Nat.le_trans hit (Nat.add_le_add_right (mix.baseline_le (.inl (mono le))) _))
      (e.1.before mix.settled) (of_decide_eq_true ok)
    exact ⟨(e.1.occurs_iff _).mpr ⟨_,rfl⟩,spec.1,fun i h => mono (spec.2 i h)⟩
  · rw [ite_eq_right ok]
    intro i
    have ready := (e.1.nextTick_spec mix.settled).1
    exact Nat.lt_of_not_ge fun hit => ok (decide_eq_true
      (Nat.le_trans hit (Nat.add_le_add_right (mix.baseline_le (.inr ready)) _)))

/-- Find the earliest threshold crossing by searching overlapping pulse offsets. -/
def firstDemandByOverlap (target : Nat) :=
  ((Cycle.Pulse.overlaps mix.extras).filterMap (mix.subsetAt target)).min?

theorem firstDemandByOverlap_spec (target : Nat) :
    match mix.firstDemandByOverlap target with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧ ∀ u, target ≤ mix.demand u → t ≤ u := by
  let hits := (Cycle.Pulse.overlaps mix.extras).filterMap (mix.subsetAt target)
  have covers (u : Nat) (ok : target ≤ mix.demand u) : ∃ t ∈ hits, t ≤ u := by
    obtain ⟨c,m,hc⟩ := (Cycle.Pulse.overlaps_spec mix.extras u).2
    obtain ⟨i,eq⟩ := (c.occurs_iff u).mp hc
    let e := (c,Cycle.Pulse.concurrent mix.extras u)
    have pass : target ≤ mix.baseline (e.1.due i) + e.2 := by
      rw [mix.decomposition u] at ok
      change target ≤ mix.baseline (c.due i) + _
      rwa [← eq]
    have spec := mix.subsetAt_spec target e
    cases h : mix.subsetAt target e <;> rw [h] at spec
    · exact (Nat.not_lt_of_ge pass (spec i)).elim
    next t =>
      exact ⟨t,List.mem_filterMap.mpr ⟨e,m,h⟩,Nat.le_trans (spec.2.2 i pass) (Nat.le_of_eq eq.symm)⟩
  unfold firstDemandByOverlap
  cases h : hits.min? with
  | none =>
    intro t
    apply Nat.lt_of_not_ge
    intro ok
    obtain ⟨v,mem,_⟩ := covers t ok
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨e,m,eq⟩ := List.mem_filterMap.mp mem
    have spec := mix.subsetAt_spec target e
    rw [eq] at spec
    have bound := (Cycle.Pulse.overlaps_spec mix.extras t).1 _ m spec.1
    dsimp only
    rw [mix.decomposition t]
    refine ⟨Nat.le_trans spec.2.1 (Nat.add_le_add_left bound _),?_⟩
    intro u ok
    obtain ⟨v,hv,le⟩ := covers u ok
    exact Nat.le_trans (least v hv) le

end Cadence.Mix
end Gamelib
