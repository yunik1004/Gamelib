import Gamelib.Presentation.Feedback.Rules

/-! Diagnose the timing of each response to one trigger occurrence. -/

namespace Gamelib.CueRule

/-- Distance in ticks from the nearest allowed time. Both endpoints count as on time. -/
inductive Timing where
  | early (ticks : Nat)
  | onTime
  | late (ticks : Nat)
  deriving DecidableEq, Repr

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (r : CueRule E C I) (c : Timed Nat (Cue E C I))

/-- Return none for a different cause, channel or asset outside the variants.
Measure early responses from the first allowed tick, even before the trigger. -/
def timing? : Option Timing :=
  if c.event.cause = r.trigger.event ∧ c.event.channel = r.channel ∧ c.event.asset ∈ r.variants then
    let first := r.trigger.atTime + r.delay.first
    let last := r.trigger.atTime + r.delay.last
    if c.atTime < first then some (.early (first - c.atTime))
    else if last < c.atTime then some (.late (c.atTime - last))
    else some .onTime
  else none

theorem timing?_eq_none_iff :
    r.timing? c = none ↔ c.event.cause ≠ r.trigger.event ∨
      c.event.channel ≠ r.channel ∨ c.event.asset ∉ r.variants := by
  unfold timing?
  split <;> simp <;> grind

theorem timing?_onTime_iff : r.timing? c = some .onTime ↔ r.accepts c := by
  simp [timing?,accepts,Interval.contains]
  grind

theorem timing?_early_iff (n : Nat) :
    r.timing? c = some (.early n) ↔
      c.event.cause = r.trigger.event ∧ c.event.channel = r.channel ∧
      c.event.asset ∈ r.variants ∧ 0 < n ∧ c.atTime + n = r.trigger.atTime + r.delay.first := by
  simp [timing?]
  grind

theorem timing?_late_iff (n : Nat) :
    r.timing? c = some (.late n) ↔
      c.event.cause = r.trigger.event ∧ c.event.channel = r.channel ∧
      c.event.asset ∈ r.variants ∧ 0 < n ∧ r.trigger.atTime + r.delay.last + n = c.atTime := by
  have := r.delay.ordered
  simp [timing?]
  grind

/-- Keep related cues in recording order with their original zero-based indices.
This report does not check the catalog or the required number of responses. -/
def timings (trace : Timeline Nat (Cue E C I)) : List (Nat × Timing) :=
  trace.zipIdx.filterMap fun (cue,i) => (r.timing? cue).map (i,·)

theorem mem_timings (trace : Timeline Nat (Cue E C I)) (i : Nat) (t : Timing) :
    (i,t) ∈ r.timings trace ↔ ∃ cue, trace[i]? = some cue ∧ r.timing? cue = some t := by
  simp [timings,List.mem_filterMap,List.mem_zipIdx_iff_getElem?,Option.map_eq_some_iff]

/-- Counting on-time rows recovers the count used by the rule, including duplicates. -/
theorem count_timings_onTime (trace : Timeline Nat (Cue E C I)) :
    (r.timings trace).countP (fun row => row.2 == .onTime) = trace.countP r.accepts := by
  rw [timings,List.countP_filterMap]
  have h : trace.zipIdx.map Prod.fst = trace := by simp
  conv => rhs; rw [← h,List.countP_map]
  apply List.countP_congr
  rintro ⟨cue,i⟩ _
  cases eq : r.timing? cue <;> simp [← timing?_onTime_iff,eq]

end Gamelib.CueRule
