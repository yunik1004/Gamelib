import Gamelib.Time.Order
import Gamelib.Interaction.Rest
import Gamelib.Interaction.Timing

namespace Gamelib.InputCue.Timing

variable {K : Type}

/-- All times are absolute ticks. An early press must meet both deadlines. -/
inductive Issue where
  | earlyRelease (start actual earliest : Nat)
  | earlyPress (actual gapUntil recoveryUntil : Nat)
  | missingRelease (start earliest : Nat)
  deriving Repr, DecidableEq

/-- A released key remembers the two independent lower bounds on its next press. -/
inductive State where
  | up (gapUntil recoveryUntil : Nat)
  | down (start : Nat)
  deriving Repr, DecidableEq

/-- Check a single key's chronological changes. Ignore repeated reports of the same state. -/
def ValidFrom (r : Timing) : State → Timeline Nat (KeyChange K) → Prop
  | .up .., [] => True
  | .down _, [] => False
  | .up g u, e :: es =>
    if e.event.down then
      g ≤ e.atTime ∧ u ≤ e.atTime ∧ ValidFrom r (.down e.atTime) es
    else ValidFrom r (.up g u) es
  | .down a, e :: es =>
    if e.event.down then ValidFrom r (.down a) es
    else a + r.hold ≤ e.atTime ∧ ValidFrom r (.up (a+r.gap) (e.atTime+r.recovery)) es

private def scan (r : Timing) : State → Timeline Nat (KeyChange K) → Option Issue
  | .up .., [] => none
  | .down a, [] => some (.missingRelease a (a+r.hold))
  | .up g u, e :: es =>
    if !e.event.down then scan r (.up g u) es
    else if e.atTime < max g u then some (.earlyPress e.atTime g u)
    else scan r (.down e.atTime) es
  | .down a, e :: es =>
    if e.event.down then scan r (.down a) es
    else if e.atTime < a + r.hold then some (.earlyRelease a e.atTime (a+r.hold))
    else scan r (.up (a+r.gap) (e.atTime+r.recovery)) es

private theorem scan_iff (r : Timing) (state : State) (es : Timeline Nat (KeyChange K)) :
    scan r state es = none ↔ ValidFrom r state es := by
  induction es generalizing state with
  | nil => cases state <;> simp [scan,ValidFrom]
  | cons e es ih =>
    cases state <;> cases h : e.event.down <;> simp [scan,ValidFrom,h,ih] <;>
      split <;> simp [ih] <;> grind

/-- First violation for one indexed key. A complete trace starts and ends released. -/
def firstIssue? (r : Timing) (idx : KeyChange.Index K) : Option Issue :=
  r.scan (.up 0 0) idx.events

theorem firstIssue_eq_none (r : Timing) (idx : KeyChange.Index K) :
    r.firstIssue? idx = none ↔ r.ValidFrom (.up 0 0) idx.events :=
  scan_iff ..

variable [DecidableEq K]

/-- A complete recording starts and ends with every key released. -/
def Valid (rules : K → Timing) (events : Timeline Nat (KeyChange K)) : Prop :=
  ∀ k, (rules k).ValidFrom (.up 0 0)
    ((events.mergeSort Timed.noLater).filter (·.event.key == k))

/-- Return the first timing violation for each key, in order of first appearance
in the source recording. Equal ticks retain source order. -/
def audit (rules : K → Timing) (events : Timeline Nat (KeyChange K)) : List (K × Issue) :=
  let sorted := TimeOrder.sort Timed.atTime events
  (events.map (·.event.key)).eraseDups.filterMap fun k =>
    ((rules k).scan (.up 0 0) (sorted.filter (·.event.key == k))).map (k, ·)

theorem audit_eq (rules : K → Timing) (events : Timeline Nat (KeyChange K)) :
    audit rules events = (events.map (·.event.key)).eraseDups.filterMap fun k =>
      ((rules k).firstIssue? (KeyChange.index k events)).map (k, ·) := by
  simp only [firstIssue?,KeyChange.index_events]
  rfl

theorem audit_iff (rules : K → Timing) (events : Timeline Nat (KeyChange K)) :
    audit rules events = [] ↔ Valid rules events := by
  simp only [audit,List.filterMap_eq_nil_iff,List.mem_eraseDups,Option.map_eq_none_iff,scan_iff]
  refine ⟨fun h k => ?_,fun h k _ => h k⟩
  by_cases mem : k ∈ events.map (·.event.key)
  · exact h k mem
  have empty : (events.mergeSort Timed.noLater).filter (·.event.key == k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e m eq
    exact mem (List.mem_map.mpr ⟨e,List.mem_mergeSort.mp m,beq_iff_eq.mp eq⟩)
  rw [empty]
  trivial

end Gamelib.InputCue.Timing
