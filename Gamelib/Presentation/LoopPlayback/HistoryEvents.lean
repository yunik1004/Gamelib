import Gamelib.Presentation.LoopPlayback.Events
import Gamelib.Presentation.LoopPlayback.History
import Gamelib.Time.SnapshotLog

/-! Query markers across commands, pauses and replay branches. -/

namespace Gamelib.LoopHistory
variable {C K E : Type} (history : LoopHistory C K) [DecidableEq C] [DecidableEq K]
variable (key : C × K) (region : Window) (markers : Timeline Nat E)

private def reader (play : LoopPlayback C K) := play.events key region markers

private def batch (play : LoopPlayback C K) (t : Nat) : Timeline Nat E :=
  match play.cursor? t key with
  | none => []
  | some c => if c.paused then [] else
    (markers.filter fun m => region.loopTick c.ticks == m.atTime).map fun m => ⟨t,m.event⟩

/-- Read global ticks across all recorded interruptions, pauses and resumes. -/
def events := history.toLog.events (reader key region markers)

theorem events_at (a b t : Nat) :
    (history.events key region markers a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then
        match history.cursor? t key with
        | none => []
        | some c => if c.paused then [] else
          (markers.filter fun m => region.loopTick c.ticks == m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  rw [events,history.toLog.events_at (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers)]
  unfold cursor? snapshot?
  cases history.toLog.snapshot? t <;> rfl

theorem events_ordered (a b : Nat) :
    (history.events key region markers a b).Pairwise (fun x y => x.atTime ≤ y.atTime) :=
  history.toLog.events_ordered (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers) (fun p => p.events_ordered key region markers) a b

theorem events_inside (a b : Nat) (x : Timed Nat E)
    (mem : x ∈ history.events key region markers a b) : a ≤ x.atTime ∧ x.atTime < b :=
  history.toLog.events_inside (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers) a b x mem

theorem events_append (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    history.events key region markers a b ++ history.events key region markers b c =
      history.events key region markers a c :=
  history.toLog.events_append (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers) (fun p => p.events_ordered key region markers)
    a b c ab bc

def Index.events (idx : Index C K) (voice : C × K) (w : Window) (cues : Timeline Nat E) :=
  idx.toSnapshotIndex.events (reader voice w cues)

theorem index_events (a b : Nat) :
    history.index.events key region markers a b = history.events key region markers a b :=
  history.toLog.index_events (reader key region markers) a b

theorem fork_events {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) (a b : Nat) (past : b ≤ cut+1) :
    branch.events key region markers a b = history.events key region markers a b :=
  history.toLog.fork_events (reader key region markers) (history.fork_log ok) a b past

end Gamelib.LoopHistory
