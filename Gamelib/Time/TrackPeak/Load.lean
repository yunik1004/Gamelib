import Gamelib.Time.CycleIndices
import Gamelib.Time.TrackPeak.Copies
import Gamelib.Time.TrackPeak.Mix

/-! Split channel demand into a nondecreasing baseline and one recurring window per track. -/

namespace Gamelib

namespace Cycle
variable (c : Cycle)

private def baseLoad (duration t : Nat) := min (c.count t) (c.peakCopies duration - 1)

private def extra (duration : Nat) : Pulse :=
  if duration = 0 then ⟨c,0⟩ else c.peakPulse duration

private theorem base_mono (duration : Nat) {a b : Nat} (le : a ≤ b) :
    c.baseLoad duration a ≤ c.baseLoad duration b := by
  unfold baseLoad
  by_cases leCount : c.count a ≤ c.count b
  · omega
  have bad := Nat.lt_of_not_ge leCount
  have := (c.lt_count _ b).mpr (Nat.le_trans ((c.lt_count _ a).mp bad) le)
  omega

private theorem base_ready (duration t u : Nat) (h : c.first + duration ≤ u) :
    c.baseLoad duration t ≤ c.baseLoad duration u := by
  by_cases pos : 0 < duration
  · have low := (c.peakCopies_bounds duration).2 pos
    have enough := c.lt_count (c.peakCopies duration - 1) u
    unfold due at enough
    unfold baseLoad
    omega
  · have z : c.peakCopies duration < 1 := by
      rw [peakCopies,Nat.div_lt_iff_lt_mul c.positive,Nat.one_mul]
      have := c.positive
      omega
    unfold baseLoad
    omega

private theorem split_load (duration t : Nat) :
    c.activeCopies duration t = c.baseLoad duration t + if (c.extra duration).active t then 1 else 0 := by
  by_cases zero : duration = 0
  · subst duration
    have z : c.peakCopies 0 < 1 := by
      rw [peakCopies,Nat.div_lt_iff_lt_mul c.positive,Nat.one_mul]
      have := c.positive
      omega
    simp [extra,Pulse.active,baseLoad,activeCopies,show c.peakCopies 0 = 0 by omega]
  let n := c.peakCopies duration
  let e := {c with first := c.first + duration}
  have low : (n-1)*c.period < duration := (c.peakCopies_bounds duration).2 (by omega)
  have pos : 0 < n := by
    have h : duration ≤ n * c.period := (c.peakCopies_bounds duration).1
    by_cases hn : n = 0
    · rw [hn,Nat.zero_mul] at h
      omega
    omega
  have base : min (c.count t) (n-1) ≤ c.count t - e.count t := by
    by_cases none : e.count t = 0
    · omega
    have prev := (e.lt_count (e.count t-1) t).mp (by omega)
    change c.first + duration + (e.count t-1)*c.period ≤ t at prev
    have reach := c.lt_count (e.count t-1+(n-1)) t
    rw [due,Nat.add_mul] at reach
    omega
  have maxLoad := c.activeCopies_le_peakCopies duration t
  simp only [extra,ite_eq_right zero,Pulse.active_iff,← activeCopies_eq_peakCopies_iff,baseLoad]
  rw [activeCopies_eq_count_sub] at maxLoad ⊢
  change c.count t - e.count t ≤ n at maxLoad
  change c.count t - e.count t = min (c.count t) (n-1) + if c.count t - e.count t = n then 1 else 0
  split <;> omega

end Cycle

namespace Cadence.Mix
variable {K : Type} (mix : Mix K)

/-- Sum each track's starts through tick `t`, capped at one below its peak
copy count. Silent tracks contribute zero. -/
def baseline (t : Nat) :=
  (mix.keys.map fun k => (mix.cycle k).baseLoad (mix.duration k) t).sum

private def baselineTR (t : Nat) :=
  mix.keys.foldl (fun n k => n + (mix.cycle k).baseLoad (mix.duration k) t) 0

@[csimp] private theorem baseline_eq : @baseline = @baselineTR := by
  funext K mix t
  rw [baseline, List.sum_eq_foldl, List.foldl_map]
  rfl

/-- One window per key, in key order. Each active window adds one copy
to the baseline. A zero-duration track has an empty window. -/
def extras := mix.keys.map fun k => (mix.cycle k).extra (mix.duration k)

/-- Each key contributes one window, including repeated keys. -/
theorem extras_length : mix.extras.length = mix.keys.length := by simp [extras]

/-- Count active copies by adding the active windows to the baseline. -/
theorem decomposition (t : Nat) :
    mix.demand t = mix.baseline t + Cycle.Pulse.concurrent mix.extras t := by
  unfold demand baseline extras Cycle.Pulse.concurrent
  generalize mix.keys = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    rw [Cycle.split_load]
    omega

/-- The latest end of any track's first clip, or zero for an empty mix.
By this tick the baseline has reached its maximum. -/
def settled :=
  (0 :: mix.keys.map fun k => (mix.cycle k).first + mix.duration k).max (by simp)

/-- The baseline never decreases and stays constant from `settled` onward. -/
theorem baseline_le {t u : Nat} (le : t ≤ u ∨ mix.settled ≤ u) :
    mix.baseline t ≤ mix.baseline u := by
  have track (k) (mem : k ∈ mix.keys) :
      (mix.cycle k).baseLoad (mix.duration k) t ≤ (mix.cycle k).baseLoad (mix.duration k) u := by
    rcases le with h | h
    · exact (mix.cycle k).base_mono _ h
    have m : (mix.cycle k).first + mix.duration k ∈
        0 :: mix.keys.map fun j => (mix.cycle j).first + mix.duration j :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
    exact (mix.cycle k).base_ready _ t u (Nat.le_trans (List.le_max_of_mem m) h)
  unfold baseline
  generalize mix.keys = ks at track ⊢
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [List.forall_mem_cons] at track
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add track.1 (ih track.2)

end Cadence.Mix
end Gamelib
