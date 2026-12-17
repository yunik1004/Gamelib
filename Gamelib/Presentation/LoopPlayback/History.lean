import Gamelib.Presentation.LoopPlayback.Basic
import Gamelib.Time.SnapshotLog.Index

/-! Record playback commands, seek through snapshots and branch plain or indexed histories. -/

namespace Gamelib

/-- Retain the active playback snapshot at each command boundary. -/
structure LoopHistory (C K : Type) where
  private mk ::
  private log : SnapshotLog (LoopPlayback.since (C := C) (K := K))

def LoopPlayback.history {C K : Type} (play : LoopPlayback C K) : LoopHistory C K :=
  ⟨.start play⟩

namespace LoopHistory
variable {C K : Type} (history : LoopHistory C K)

/-- Use the recorded snapshots with generic snapshot queries. -/
def toLog := history.log

def latest := history.log.latest

def snapshot? (tick : Nat) := history.toLog.snapshot? tick

variable [DecidableEq C] [DecidableEq K]

private def update (command : LoopPlayback C K → Option (LoopPlayback C K)) :
    Option (LoopHistory C K) := do
  let next ← command history.latest
  return ⟨← history.log.push? next⟩

def retarget (target : LoopScene C K) (w : Window) :=
  history.update (·.retarget target w)

def setPaused (tick : Nat) (select : C → K → Bool) (paused : Bool) :=
  history.update (·.setPaused tick select paused)

def cursor? (tick : Nat) (key : C × K) :=
  (history.snapshot? tick).bind (·.cursor? tick key)

variable (key : C × K)

/-- Seek through recorded commands and extend the index as new commands arrive. -/
structure Index (C K : Type) where
  private mk ::
  private rows : SnapshotLog.Index (LoopPlayback.since (C := C) (K := K))

/-- Access the playback index without rebuilding it from the log. -/
def Index.toSnapshotIndex (idx : Index C K) := idx.rows

def index : Index C K := ⟨history.log.index⟩

def Index.toHistory (idx : Index C K) : LoopHistory C K := ⟨idx.rows.toLog⟩

private def Index.update (idx : Index C K)
    (command : LoopPlayback C K → Option (LoopPlayback C K)) : Option (Index C K) := do
  let next ← command idx.toHistory.latest
  return ⟨← idx.rows.push? next⟩

def Index.retarget (idx : Index C K) (target : LoopScene C K) (w : Window) :=
  idx.update (·.retarget target w)

def Index.setPaused (idx : Index C K) (tick : Nat) (select : C → K → Bool) (paused : Bool) :=
  idx.update (·.setPaused tick select paused)

omit [DecidableEq C] [DecidableEq K] in
private theorem index_update (command : LoopPlayback C K → Option (LoopPlayback C K)) :
    history.index.update command = (history.update command).map index := by
  unfold Index.update update
  change (do
    let next ← command history.latest
    return Index.mk (← history.log.index.push? next)) = _
  cases command history.latest with
  | none => rfl
  | some next =>
    simp only [Option.bind_eq_bind,Option.bind_some,SnapshotLog.index_push]
    cases history.log.push? next <;> rfl

theorem index_retarget (target : LoopScene C K) (w : Window) :
    history.index.retarget target w = (history.retarget target w).map index :=
  history.index_update _

theorem index_setPaused (tick : Nat) (select : C → K → Bool) (paused : Bool) :
    history.index.setPaused tick select paused = (history.setPaused tick select paused).map index :=
  history.index_update _

def Index.snapshot? (idx : Index C K) (tick : Nat) := idx.rows.snapshot? tick

def Index.cursor? (idx : Index C K) (tick : Nat) (voice : C × K) :=
  (idx.snapshot? tick).bind (·.cursor? tick voice)

omit [DecidableEq C] [DecidableEq K] in
theorem index_snapshot (tick : Nat) :
    history.index.snapshot? tick = history.snapshot? tick :=
  history.log.index_snapshot tick

theorem index_cursor (tick : Nat) :
    history.index.cursor? tick key = history.cursor? tick key := by
  rw [Index.cursor?,index_snapshot,cursor?]

section
omit [DecidableEq C] [DecidableEq K]

/-- Retain the last schedule at or before the cut, including its unfinished fades. -/
def fork? (cut : Nat) : Option (LoopHistory C K) :=
  (history.log.fork? cut).map LoopHistory.mk

def Index.fork? (idx : Index C K) (cut : Nat) : Option (LoopHistory C K) :=
  (idx.rows.fork? cut).map LoopHistory.mk

theorem index_fork (cut : Nat) : history.index.fork? cut = history.fork? cut := by
  simp only [Index.fork?,index,SnapshotLog.index_fork,fork?]

/-- Keep the playback index through the cut for repeated seeks and new commands. -/
def Index.forkIndexed? (idx : Index C K) (cut : Nat) : Option (Index C K) :=
  (idx.rows.forkIndexed? cut).map Index.mk

theorem index_forkIndexed (cut : Nat) :
    history.index.forkIndexed? cut = (history.fork? cut).map index := by
  simp only [Index.forkIndexed?,index,SnapshotLog.index_forkIndexed,fork?]
  cases history.log.fork? cut <;> rfl

theorem fork_log {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) : history.toLog.fork? cut = some branch.toLog := by
  obtain ⟨l,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact h

theorem fork_snapshot {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) (tick : Nat) :
    branch.snapshot? tick = history.snapshot? (min cut tick) :=
  history.log.fork_snapshot (history.fork_log ok) tick

end

theorem fork_cursor {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) (tick : Nat) (past : tick ≤ cut) :
    branch.cursor? tick key = history.cursor? tick key := by
  rw [cursor?,history.fork_snapshot ok,Nat.min_eq_right past,cursor?]

end LoopHistory
end Gamelib
