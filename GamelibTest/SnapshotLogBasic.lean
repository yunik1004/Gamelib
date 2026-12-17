import Gamelib.Time.SnapshotLog.Basic

open Gamelib

private def tick (p : Nat × Nat) := p.1
private def start : SnapshotLog tick := .start (2,0)

#guard (SnapshotLog.ofEntries? (since := tick) [] (by simp)).isNone
#guard (start.extend? []).any fun log => log.entries == [(2,0)]
#guard (start.extend? [(4,1),(3,2)]).isNone
#guard (start.extend? [(2,1),(4,2),(4,3),(9,4)]).any fun log =>
  log.entries == [(9,4),(4,3),(2,1)] && (log.fork? 1).isNone &&
  (log.fork? 2).any (fun branch => branch.entries == [(2,1)]) &&
  (log.fork? 9).any (fun branch => branch.entries == log.entries) &&
  (SnapshotLog.ofEntries? log.entries log.entries_ordered).any fun copy =>
    copy.snapshot? 8 == some (4,3)

example {S : Type} {since : S → Nat} (log : SnapshotLog since) :
    SnapshotLog.ofEntries? log.entries log.entries_ordered = some log :=
  log.ofEntries_entries
