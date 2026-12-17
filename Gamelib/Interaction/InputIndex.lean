import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.ChartIndex
import Gamelib.Core.Grouping.Distinct
import Gamelib.Interaction.Review
import Gamelib.Interaction.TimingAudit

/-! Prepare one recording for chart judgments, timing audits and rest checks across keys. -/

namespace Gamelib.KeyChange
open InputCue

/-- Keys follow their first appearance in the source. Each lookup returns one
key's changes in chronological order, preserving source order at equal ticks. -/
structure RecordingIndex (K : Type) where
  private mk ::
  keys : List K
  lookup : K → Index K
  /-- Last event tick, or zero for an empty recording. -/
  lastTick : Nat
  private chart : ChartIndex K

variable {K : Type} [DecidableEq K] [Hashable K]

/-- Group once and index each key independently. Missing keys have empty histories. -/
@[noinline] def prepare (events : Timeline Nat (KeyChange K)) : RecordingIndex K :=
  let chart := prepareChart events
  ⟨distinctFirst (events.map (·.event.key)),chart.lookup,reviewEnd [] events,chart⟩

theorem prepare_keys (events : Timeline Nat (KeyChange K)) :
    (prepare events).keys = (events.map (·.event.key)).eraseDups :=
  distinctFirst_eq _

theorem prepare_lookup (events : Timeline Nat (KeyChange K)) (k : K) :
    (prepare events).lookup k = index k events :=
  prepareChart_lookup events [] k

/-- Check a closed rest interval, carrying in the key state from before the recording. -/
def RecordingIndex.quiet (idx : RecordingIndex K) (k : K) (span : Interval Nat)
    (held : Bool := false) : Bool :=
  (idx.lookup k).quiet span held

theorem prepare_quiet (events : Timeline Nat (KeyChange K)) (k : K) (span : Interval Nat)
    (held : Bool) :
    (prepare events).quiet k span held = quiet k span events held := by
  rw [RecordingIndex.quiet,prepare_lookup,index_quiet]

/-- Report the first issue on each failing key, in source key order.
Changing the rules does not require rebuilding the index. -/
def RecordingIndex.audit (idx : RecordingIndex K) (rules : K → Timing) : List (K × Timing.Issue) :=
  idx.keys.filterMap fun k => ((rules k).firstIssue? (idx.lookup k)).map (k, ·)

theorem prepare_audit (events : Timeline Nat (KeyChange K)) (rules : K → Timing) :
    (prepare events).audit rules = Timing.audit rules events := by
  simp only [RecordingIndex.audit,prepare_keys,prepare_lookup,Timing.audit_eq]

/-- Fresh presses from an initially released recording. Preserve original
input positions as IDs. The first request computes the list and caches it. -/
def RecordingIndex.presses (idx : RecordingIndex K) := idx.chart.presses

theorem prepare_presses (events : Timeline Nat (KeyChange K)) :
    (prepare events).presses = Press.edges events := rfl

/-- Judge all chart rows through the query tick, starting with all keys up.
Future presses cannot own prompts or appear as unused presses. -/
def RecordingIndex.judge (idx : RecordingIndex K) (cs : List (InputCue K)) (now : Nat) :
    Judgments K :=
  idx.chart.judge cs now

theorem prepare_judge (events : Timeline Nat (KeyChange K)) (cs : List (InputCue K)) (now : Nat) :
    (prepare events).judge cs now = InputCue.judge cs events now :=
  prepareChart_judge events [] cs now

/-- Judge every chart row and audit the entire recording. Extra presses
after the chart ends remain in the unused list. -/
def RecordingIndex.review (idx : RecordingIndex K) (rules : K → Timing)
    (cs : List (InputCue K)) : RecordingReport K :=
  ⟨idx.judge cs (max (reviewEnd cs []) idx.lastTick),idx.audit rules⟩

theorem prepare_review (events : Timeline Nat (KeyChange K)) (rules : K → Timing)
    (cs : List (InputCue K)) :
    (prepare events).review rules cs = InputCue.review rules cs events := by
  rw [RecordingIndex.review,prepare_judge,prepare_audit,InputCue.review,reviewEnd_eq cs events]
  rfl

end Gamelib.KeyChange
