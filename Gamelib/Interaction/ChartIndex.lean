import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.Consumption

namespace Gamelib.KeyChange
open InputCue

/-- Keep the same starting keys for press extraction and closed rest intervals. -/
structure ChartIndex (K : Type) where
  private mk ::
  lookup : K → Index K
  private held : List K
  private fresh : Thunk (List (Press K))

variable {K : Type} [DecidableEq K] [Hashable K]

/-- Index a recording once for several charts or query ticks. Pass the keys
already down before the first event, including keys absent from the recording. -/
@[noinline] def prepareChart (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    ChartIndex K :=
  let groups := events.groupByKey (·.event.key)
  let indices := groups.map fun key xs => index key xs
  ⟨(fun k => indices.getD k (index k [])), held, Thunk.mk fun _ => Press.edges events held⟩

private theorem group_lookup (events : Timeline Nat (KeyChange K)) (k : K) :
    ((events.groupByKey (·.event.key))[k]?).getD [] = events.filter (·.event.key == k) := by
  induction events with
  | nil => simp [List.groupByKey]
  | cons e es ih =>
    unfold List.groupByKey at *
    rw [List.foldr_cons,Std.HashMap.getElem?_alter,List.filter_cons]
    split <;> simp_all

theorem prepareChart_lookup (events : Timeline Nat (KeyChange K)) (held : List K) (k : K) :
    (prepareChart events held).lookup k = index k events := by
  have same : index k (events.filter (·.event.key == k)) = index k events := by
    simp [index,List.filter_filter]
  rw [← same,← group_lookup]
  simp only [prepareChart,Std.HashMap.getD_map]
  cases (events.groupByKey (·.event.key))[k]? <;> rfl

/-- Compute fresh presses on first use, preserving original input positions. -/
def ChartIndex.presses (idx : ChartIndex K) := idx.fresh.get

theorem prepareChart_presses (events : Timeline Nat (KeyChange K)) (held : List K) :
    (prepareChart events held).presses = Press.edges events held := rfl

/-- Judge through the query tick. Only a release followed by another down
report can trigger a fresh press on a key that started held. -/
def ChartIndex.judge (idx : ChartIndex K) (cs : List (InputCue K)) (now : Nat) : Judgments K :=
  judgeWith cs idx.presses (fun k s h => (idx.lookup k).quiet s h) now idx.held

theorem prepareChart_judge (events : Timeline Nat (KeyChange K)) (held : List K)
    (cs : List (InputCue K)) (now : Nat) :
    (prepareChart events held).judge cs now = InputCue.judge cs events now held := by
  simp only [ChartIndex.judge,prepareChart_presses,prepareChart_lookup,index_quiet]
  exact judgeWith_edges cs events now held

end Gamelib.KeyChange
