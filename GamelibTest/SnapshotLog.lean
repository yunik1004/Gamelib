import Gamelib.Time.SnapshotLog.Index

open Gamelib

private def start : SnapshotLog (fun p : Nat × Nat => p.1) := .start (2,0)

#guard (start.index.forkIndexed? 1).isNone
#guard (start.index.forkIndexed? 2).any fun idx => idx.snapshot? 7 == some (2,0)

#guard (start.index.extend? [(4,1),(4,2),(9,3)]).any fun original =>
  (original.forkIndexed? 8).any fun branch =>
    branch.snapshot? 1 == none && branch.snapshot? 9 == some (4,2) &&
    (branch.push? (3,5)).isNone &&
    (branch.extend? [(4,6),(8,7)]).any fun updated =>
      updated.snapshot? 4 == some (4,6) && updated.snapshot? 9 == some (8,7) &&
      branch.snapshot? 4 == some (4,2) && original.snapshot? 9 == some (9,3) &&
      (updated.forkIndexed? 3).any fun earlier => earlier.toLog.latest == (2,0)

#guard (start.index.extend? [(4,1),(4,2),(9,3)]).any fun idx =>
  (List.range 13).all fun cut =>
    (List.range 16).all fun tick =>
      ((idx.forkIndexed? cut).bind (·.snapshot? tick)) == idx.snapshot? (min cut tick)

example (log : SnapshotLog (fun n : Nat => n)) (cut : Nat) :
    log.index.forkIndexed? cut = (log.fork? cut).map SnapshotLog.index :=
  log.index_forkIndexed cut

#guard (start.index.extend? [(4,1),(4,2),(9,3)]).any fun idx =>
  idx.before 0 == [] && idx.before 4 == [(2,0)] &&
  idx.before 10 == [(9,3),(4,2),(2,0)] &&
  (idx.extend? [(10,4),(9,5)]).isNone

example {S : Type} {since : S → Nat} (idx : SnapshotLog.Index since) (states : List S) :
    idx.extend? states = (idx.toLog.extend? states).map SnapshotLog.index :=
  idx.extend_eq states
