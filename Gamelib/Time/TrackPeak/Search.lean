import Gamelib.Time.Pulse.Search
import Gamelib.Time.TrackPeak.Pair
import Gamelib.Time.TrackPeak.Mix
import Gamelib.Time.TrackPeak.Overlap
import Gamelib.Time.TrackPeak.Phases

/-! Choose a search strategy for peak demand, threshold crossings and channel overloads. -/

namespace Gamelib
namespace Cadence

private theorem firstDemand_none {demand : Nat → Nat} {target peak tick : Nat}
    {first : Option Nat} (attained : peak = demand tick) (bound : ∀ t, demand t ≤ peak)
    (spec : match first with
      | none => ∀ t, demand t < target
      | some t => target ≤ demand t ∧ ∀ u, target ≤ demand u → t ≤ u) :
    first = none ↔ peak < target := by
  cases first with
  | none => exact iff_of_true rfl (attained.symm ▸ spec tick)
  | some t => exact iff_of_false (by simp) (Nat.not_lt.mpr (Nat.le_trans spec.1 (bound t)))

namespace Mix
variable {K I : Type}

variable (mix : Mix K)

private def usePulses : Bool := Cycle.Pulse.combinations mix.peakPulses ≤ mix.startCount

private def jointPeak :=
  if mix.usePulses then Cycle.Pulse.firstCommon mix.peakPulses else none

private theorem jointPeak_bound {t : Nat} (h : mix.jointPeak = some t) :
    mix.upperBound ≤ mix.demand t := by
  unfold jointPeak at h
  split at h
  · have spec := Cycle.Pulse.firstCommon_spec mix.peakPulses
    rw [h] at spec
    exact (mix.peakPulses_iff t).mp spec.1
  · contradiction

private def useSubsets : Bool := mix.overlapCount ≤ mix.startCount

/-- One tick of maximum demand. Prefer an aligned start when available. -/
def peakTick :=
  match mix.alignedStarts with
  | some c => c.first
  | none =>
    match mix.jointPeak with
    | some t => t
    | none => if mix.useSubsets then mix.peakTickByOverlap else mix.peakTickByPhase

def peakDemand := mix.demand mix.peakTick

theorem peakDemand_spec (t : Nat) : mix.demand t ≤ mix.peakDemand := by
  unfold peakDemand peakTick
  cases h : mix.alignedStarts with
  | none =>
    cases j : mix.jointPeak with
    | none =>
      dsimp only
      split
      · exact mix.peakTickByOverlap_spec t
      · exact mix.peakTickByPhase_spec t
    | some u => exact Nat.le_trans (mix.upperBound_spec t).1 (mix.jointPeak_bound j)
  | some c =>
    rw [show mix.demand c.first = mix.upperBound from mix.aligned_peak h]
    exact (mix.upperBound_spec t).1

-- After a track reaches its first peak it can dip by at most one copy.
private theorem copies_after_peak (c : Cycle) (duration t : Nat)
    (h : (c.peakStarts duration).first ≤ t) :
    c.peakCopies duration ≤ c.activeCopies duration t + 1 := by
  let n := c.peakCopies duration
  let e := {c with first := c.first + duration}
  rw [Cycle.activeCopies_eq_count_sub]
  change n ≤ c.count t - e.count t + 1
  have enough := (c.lt_count (n-1) t).mpr h
  by_cases zero : e.count t = 0
  · omega
  have prev := (e.lt_count (e.count t-1) t).mp (by omega)
  change c.first + duration + (e.count t-1)*c.period ≤ t at prev
  have bound : (n-1)*c.period ≤ duration := by
    rw [Nat.sub_mul,Nat.one_mul]
    have bound : n*c.period ≤ duration + c.period - 1 := Nat.div_mul_le_self _ _
    omega
  have reach := c.lt_count (e.count t-1+(n-1)) t
  rw [Cycle.due,Nat.add_mul] at reach
  omega

/-- For two tracks the separate peaks either coincide or miss by one copy.
At the later of the two first peak starts, the other track is at most
one copy below its own peak. This also covers silent tracks. -/
theorem peakDemand_pair (a b : K) (keys : mix.keys = [a,b]) :
    mix.peakDemand = if (Cycle.Pulse.firstCommon mix.peakPulses).isSome then
      mix.upperBound else mix.upperBound - 1 := by
  have spec := Cycle.Pulse.firstCommon_spec mix.peakPulses
  have le : mix.peakDemand ≤ mix.upperBound := (mix.upperBound_spec _).1
  cases h : Cycle.Pulse.firstCommon mix.peakPulses with
  | some t =>
    rw [h] at spec
    exact Nat.le_antisymm le (Nat.le_trans ((mix.peakPulses_iff t).mp spec.1) (mix.peakDemand_spec t))
  | none =>
    rw [h] at spec
    have strict : mix.peakDemand < mix.upperBound :=
      Nat.lt_of_not_ge fun hit => spec mix.peakTick ((mix.peakPulses_iff _).mpr hit)
    let first (k : K) := ((mix.cycle k).peakStarts (mix.duration k)).first
    have peak (k : K) :
        (mix.cycle k).activeCopies (mix.duration k) (first k) =
          (mix.cycle k).peakCopies (mix.duration k) :=
      (mix.cycle k).activeCopies_eq_peakCopies_of_occurs ⟨Nat.le_refl _,by simp [first]⟩
    have lower : mix.upperBound ≤ mix.peakDemand + 1 := by
      rcases Nat.le_total (first a) (first b) with ab | ba
      · have almost := copies_after_peak (mix.cycle a) (mix.duration a) (first b) ab
        have best := mix.peakDemand_spec (first b)
        simp [demand,upperBound,keys,peak] at best ⊢
        omega
      · have almost := copies_after_peak (mix.cycle b) (mix.duration b) (first a) ba
        have best := mix.peakDemand_spec (first a)
        simp [demand,upperBound,keys,peak] at best ⊢
        omega
    change mix.peakDemand = mix.upperBound - 1
    omega

private def peakDemandFast :=
  match mix.keys with
  | [_,_] =>
    if (Cycle.Pulse.firstCommon mix.peakPulses).isSome then mix.upperBound else mix.upperBound - 1
  | _ => mix.demand mix.peakTick

@[csimp] private theorem peakDemand_eq_fast : @peakDemand = @peakDemandFast := by
  funext K mix
  unfold peakDemandFast
  split
  · exact mix.peakDemand_pair _ _ (by assumption)
  · rfl

/-- Earliest tick reaching a demand threshold. Use limit + 1 to locate
the first overload, or peakDemand to locate the first peak. -/
def firstDemand (target : Nat) : Option Nat :=
  if target ≤ mix.demand 0 then some 0
  else if target = 1 then mix.firstActive?
  else if mix.upperBound < target then none
  else if target = mix.upperBound ∧ mix.usePulses then
    Cycle.Pulse.firstCommon mix.peakPulses
  else if mix.useSubsets then mix.firstDemandByOverlap target
  else Internal.scanPhases mix target

theorem firstDemand_spec (target : Nat) :
    match mix.firstDemand target with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧
        ∀ u, target ≤ mix.demand u → t ≤ u := by
  unfold firstDemand
  by_cases initial : target ≤ mix.demand 0
  · rw [ite_eq_left initial]
    exact ⟨initial,fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right initial]
  by_cases one : target = 1
  · subst target
    rw [ite_eq_left rfl]
    exact mix.firstActive_spec
  rw [ite_eq_right one]
  by_cases high : mix.upperBound < target
  · rw [ite_eq_left high]
    exact fun t => Nat.lt_of_le_of_lt (mix.upperBound_spec t).1 high
  rw [ite_eq_right high]
  by_cases fast : target = mix.upperBound ∧ mix.usePulses
  · rw [ite_eq_left fast]
    have spec := Cycle.Pulse.firstCommon_spec mix.peakPulses
    rw [fast.1]
    cases h : Cycle.Pulse.firstCommon mix.peakPulses <;> rw [h] at spec
    · exact fun t => Nat.lt_of_not_ge fun le => spec t ((mix.peakPulses_iff t).mpr le)
    · exact ⟨(mix.peakPulses_iff _).mp spec.1,
        fun u le => spec.2 u ((mix.peakPulses_iff u).mpr le)⟩
  · rw [ite_eq_right fast]
    by_cases small : mix.useSubsets
    · rw [ite_eq_left small]
      exact mix.firstDemandByOverlap_spec target
    rw [ite_eq_right small]
    exact Internal.scanPhases_spec mix target

private theorem firstDemand_unique (target : Nat) {hit : Option Nat}
    (b : match hit with
      | none => ∀ t, mix.demand t < target
      | some t => target ≤ mix.demand t ∧ ∀ u, target ≤ mix.demand u → t ≤ u) :
    mix.firstDemand target = hit := by
  have a := mix.firstDemand_spec target
  cases ha : mix.firstDemand target <;> rw [ha] at a <;>
    cases hb : hit <;> rw [hb] at b
  · exact (Nat.not_lt_of_ge b.1 (a _)).elim
  · exact (Nat.not_lt_of_ge a.1 (b _)).elim
  · exact congrArg some (Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1))

private def firstDemandFast (target : Nat) :=
  match mix.keys with
  | [_,_] =>
    if target ≤ mix.demand 0 then some 0
    else if target = 1 then mix.firstActive?
    else if mix.upperBound < target then none
    else if target = mix.upperBound then Cycle.Pulse.firstCommon mix.peakPulses
    else match mix.extras with
      | [a,b] => Internal.pairDemand mix target a b
      | _ => none
  | _ => mix.firstDemand target

@[csimp] private theorem firstDemand_eq_fast : @firstDemand = @firstDemandFast := by
  funext K mix target
  unfold firstDemandFast
  split
  · next x y keys =>
      by_cases initial : target ≤ mix.demand 0
      · rw [firstDemand,ite_eq_left initial,ite_eq_left initial]
      rw [ite_eq_right initial]
      by_cases one : target = 1
      · rw [ite_eq_left one,one]
        exact mix.firstDemand_unique 1 mix.firstActive_spec
      rw [ite_eq_right one]
      by_cases high : mix.upperBound < target
      · rw [ite_eq_left high]
        exact mix.firstDemand_unique target (hit := none)
          (fun t => Nat.lt_of_le_of_lt (mix.upperBound_spec t).1 high)
      rw [ite_eq_right high]
      by_cases top : target = mix.upperBound
      · rw [ite_eq_left top,top]
        apply mix.firstDemand_unique
        have spec := Cycle.Pulse.firstCommon_spec mix.peakPulses
        cases h : Cycle.Pulse.firstCommon mix.peakPulses <;> rw [h] at spec
        · exact fun t => Nat.lt_of_not_ge fun le => spec t ((mix.peakPulses_iff t).mpr le)
        · exact ⟨(mix.peakPulses_iff _).mp spec.1,
            fun u le => spec.2 u ((mix.peakPulses_iff u).mpr le)⟩
      rw [ite_eq_right top]
      obtain ⟨a,b,h⟩ : ∃ a b, mix.extras = [a,b] := by
        simp [extras,keys]
      rw [h]
      exact mix.firstDemand_unique target (Internal.pairDemand_spec mix target a b h)
  · rfl

/-- Earliest peak on the original clock. A silent mix peaks at tick zero. -/
def firstPeakTick : Nat := (mix.firstDemand mix.peakDemand).getD 0

theorem firstPeakTick_spec :
    mix.demand mix.firstPeakTick = mix.peakDemand ∧
    ∀ t, mix.demand t = mix.peakDemand → mix.firstPeakTick ≤ t := by
  have h := mix.firstDemand_spec mix.peakDemand
  unfold firstPeakTick
  cases eq : mix.firstDemand mix.peakDemand with
  | none =>
    rw [eq] at h
    exact False.elim (Nat.lt_irrefl _ (h mix.peakTick))
  | some u =>
    rw [eq] at h
    exact ⟨Nat.le_antisymm (mix.peakDemand_spec u) h.1,fun t hit => h.2 t (Nat.le_of_eq hit.symm)⟩

/-- A threshold goes unreached exactly when it exceeds the peak. -/
theorem firstDemand_eq_none_iff (target : Nat) :
    mix.firstDemand target = none ↔ mix.peakDemand < target :=
  firstDemand_none (tick := mix.peakTick) rfl mix.peakDemand_spec (mix.firstDemand_spec target)

/-- The two searches can pick different peak ticks, but the channel counts agree. -/
theorem peakDemand_eq_byOverlap : mix.peakDemand = mix.demand mix.peakTickByOverlap :=
  Nat.le_antisymm (mix.peakTickByOverlap_spec mix.peakTick) (mix.peakDemand_spec _)

/-- The phase search and the adaptive search give the same peak count. -/
theorem peakDemand_eq_byPhase : mix.peakDemand = mix.demand mix.peakTickByPhase :=
  Nat.le_antisymm (mix.peakTickByPhase_spec mix.peakTick) (mix.peakDemand_spec _)

theorem firstDemand_one : mix.firstDemand 1 = mix.firstActive? :=
  mix.firstDemand_unique 1 mix.firstActive_spec

theorem firstDemand_eq_byOverlap (target : Nat) :
    mix.firstDemand target = mix.firstDemandByOverlap target :=
  mix.firstDemand_unique target (mix.firstDemandByOverlap_spec target)

theorem firstDemand_eq_byPhase (target : Nat) :
    mix.firstDemand target = mix.firstDemandByPhase target :=
  mix.firstDemand_unique target (mix.firstDemandByPhase_spec target)

/-- First tick with more active copies than available channels.
Demand equal to the limit still fits. -/
def firstOverload? (limit : Nat) := mix.firstDemand (limit + 1)

theorem firstOverload_spec (limit : Nat) :
    match mix.firstOverload? limit with
    | none => ∀ t, mix.demand t ≤ limit
    | some t => limit < mix.demand t ∧
        ∀ u, limit < mix.demand u → t ≤ u := by
  unfold firstOverload?
  have h := mix.firstDemand_spec (limit + 1)
  cases hit : mix.firstDemand (limit + 1) <;> rw [hit] at h
  · exact fun t => Nat.le_of_lt_succ (h t)
  · exact h

theorem firstOverload_none (limit : Nat) :
    mix.firstOverload? limit = none ↔ mix.peakDemand ≤ limit := by
  rw [firstOverload?, Mix.firstDemand_eq_none_iff, Nat.lt_succ_iff]

end Mix

namespace Timing
variable {K I : Type} [DecidableEq K] [DecidableEq I] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat) (owner : I)

theorem toMix_peakDemand :
    (timing.toMix keys bus duration owner).peakDemand = timing.peakDemand keys bus duration owner :=
  (timing.toMix keys bus duration owner).peakDemand_eq_byPhase

/-- Earliest tick reaching the threshold, or none if it is never reached. -/
def firstDemand (target : Nat) := (timing.toMix keys bus duration owner).firstDemand target

theorem firstDemand_spec (target : Nat) :
    match timing.firstDemand keys bus duration owner target with
    | none => ∀ t, timing.demand keys bus duration owner t < target
    | some t => target ≤ timing.demand keys bus duration owner t ∧
        ∀ u, target ≤ timing.demand keys bus duration owner u → t ≤ u := by
  exact (timing.toMix keys bus duration owner).firstDemand_spec target

/-- Earliest peak of the selected bus, including tick zero for an idle bus. -/
def firstPeakTick : Nat := (timing.toMix keys bus duration owner).firstPeakTick

theorem firstPeakTick_spec :
    timing.demand keys bus duration owner (timing.firstPeakTick keys bus duration owner) =
      timing.peakDemand keys bus duration owner ∧
    ∀ t, timing.demand keys bus duration owner t = timing.peakDemand keys bus duration owner →
      timing.firstPeakTick keys bus duration owner ≤ t := by
  rw [← timing.toMix_peakDemand keys bus duration owner]
  exact (timing.toMix keys bus duration owner).firstPeakTick_spec

/-- A threshold goes unreached exactly when it exceeds the peak. -/
theorem firstDemand_eq_none_iff (target : Nat) :
    timing.firstDemand keys bus duration owner target = none ↔
      timing.peakDemand keys bus duration owner < target :=
  firstDemand_none (tick := timing.peakTick keys bus duration owner) rfl
    (timing.peakDemand_spec keys bus duration owner) (timing.firstDemand_spec keys bus duration owner target)

/-- First tick with more active copies than available channels.
Demand equal to the limit still fits. -/
def firstOverload? (limit : Nat) := timing.firstDemand keys bus duration owner (limit + 1)

theorem firstOverload_spec (limit : Nat) :
    match timing.firstOverload? keys bus duration owner limit with
    | none => ∀ t, timing.demand keys bus duration owner t ≤ limit
    | some t => limit < timing.demand keys bus duration owner t ∧
        ∀ u, limit < timing.demand keys bus duration owner u → t ≤ u := by
  exact (timing.toMix keys bus duration owner).firstOverload_spec limit

theorem firstOverload_none (limit : Nat) :
    timing.firstOverload? keys bus duration owner limit = none ↔ timing.peakDemand keys bus duration owner ≤ limit := by
  rw [firstOverload?, Timing.firstDemand_eq_none_iff, Nat.lt_succ_iff]

end Timing
end Cadence
end Gamelib
