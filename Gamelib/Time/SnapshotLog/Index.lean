import Gamelib.Core.Threshold.Basic
import Gamelib.Time.SnapshotLog.Basic

/-! Build a binary search index and keep it aligned across updates and forks. -/

namespace Gamelib.SnapshotLog
variable {S : Type} {since : S → Nat} (log : SnapshotLog since)

private def build : List S → Array (List S) → Array (List S)
  | [], acc => acc
  | x :: xs, acc => build xs (acc.push (x :: xs))

/-- An index for repeated seeks. Each entry shares a suffix of the log. -/
structure Index {S : Type} (since : S → Nat) where
  private mk ::
  private source : SnapshotLog since
  private rows : Array (List S)

  private aligned : rows = (build source.entries #[]).reverse

def index : Index since := ⟨log,(build log.entries #[]).reverse,rfl⟩

/-- Build the index outside the query loop, including in pure computations. -/
@[noinline] def withIndex {R : Type} (query : Index since → R) : R := query log.index

private theorem build_spec (xs : List S) (acc : Array (List S)) :
    (build xs acc).size = acc.size + xs.length ∧
    (∀ i, i < acc.size → (build xs acc)[i]? = acc[i]?) ∧
    ∀ i, ((build xs acc)[acc.size+i]?).getD [] = xs.drop i := by
  induction xs generalizing acc with
  | nil =>
    simp [build]
  | cons x xs ih =>
    rw [build]
    obtain ⟨size,left,right⟩ := ih (acc.push (x :: xs))
    simp only [Array.size_push] at size left right
    refine ⟨by simp only [List.length_cons]; omega,?_,?_⟩
    · intro i h
      rw [left i (by omega),Array.getElem?_push,ite_eq_right (by omega)]
    · rintro (_|i)
      · rw [Nat.add_zero,left _ (by omega),Array.getElem?_push,ite_eq_left rfl]
        rfl
      rw [show acc.size + (i+1) = acc.size + 1 + i by omega,right,List.drop_succ_cons]

private theorem build_prefix (xs : List S) (front acc : Array (List S)) :
    build xs (front ++ acc) = front ++ build xs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [build,← Array.append_push,ih,build]

private theorem build_cons (x : S) (xs : List S) :
    (build (x :: xs) #[]).reverse = (build xs #[]).reverse.push (x :: xs) := by
  have h := build_prefix xs #[x :: xs] #[]
  simp only [Array.append_empty] at h
  rw [build]
  change (build xs #[x :: xs]).reverse = _
  rw [h,Array.reverse_append]
  simp

def Index.toLog (idx : Index since) := idx.source

theorem Index.reindex (idx : Index since) : idx.toLog.index = idx := by
  obtain ⟨source,rows,aligned⟩ := idx
  subst rows
  rfl

private def Index.nextRows (idx : Index since) (next : S) (updated : SnapshotLog since) :=
  let rows := if since next = since idx.source.latest then idx.rows.pop else idx.rows
  rows.push updated.entries

private theorem Index.nextRows_eq (idx : Index since) (next : S) (updated : SnapshotLog since)
    (ok : idx.source.push? next = some updated) :
    idx.nextRows next updated = (build updated.entries #[]).reverse := by
  rw [nextRows,idx.source.entries_push ok,build_cons]
  split
  · rw [idx.aligned]
    simp [entries,build_cons]
  rw [idx.aligned]

/-- Append a timestamp or replace the final one, retaining the older index entries. -/
def Index.push? (idx : Index since) (next : S) : Option (Index since) :=
  match h : idx.source.push? next with
  | none => none
  | some updated =>
    some ⟨updated,idx.nextRows next updated,idx.nextRows_eq next updated h⟩

theorem index_push (next : S) :
    log.index.push? next = (log.push? next).map index := by
  unfold Index.push?
  split
  · rename_i h
    change log.push? next = none at h
    rw [h]
    rfl
  · rename_i updated h
    change log.push? next = some updated at h
    rw [h]
    exact congrArg some (Index.reindex _).symm

/-- Consume a batch in order. The first rewind rejects the whole batch. -/
def Index.extend? (idx : Index since) (states : List S) :=
  states.foldlM Index.push? idx

theorem index_extend (states : List S) :
    log.index.extend? states = (states.foldlM push? log).map index := by
  unfold Index.extend?
  induction states generalizing log with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,index_push]
    cases log.push? x with
    | none => rfl
    | some updated => exact ih updated

theorem Index.extend_eq (idx : Index since) (states : List S) :
    idx.extend? states = (idx.toLog.extend? states).map index := by
  have h := idx.toLog.index_extend states
  rw [idx.reindex] at h
  exact h

theorem Index.extend_valid (idx : Index since) (states : List S) :
    (idx.extend? states).isSome ↔
      (since idx.toLog.latest :: states.map since).Pairwise (· ≤ ·) := by
  rw [idx.extend_eq,Option.isSome_map,SnapshotLog.extend_valid]

private def Index.row (idx : Index since) (i : Nat) :=
  if i < idx.rows.size then (idx.rows[idx.rows.size - 1 - i]?).getD [] else []

private theorem index_row (i : Nat) :
    log.index.row i = log.entries.drop i := by
  obtain ⟨sz,_,rows⟩ := build_spec log.entries #[]
  simp only [Array.size_empty,Nat.zero_add] at sz rows
  unfold Index.row index
  simp only [Array.size_reverse]
  split
  · rename_i h
    rw [Array.getElem?_reverse (by omega),show (build log.entries #[]).size - 1 -
      ((build log.entries #[]).size - 1 - i) = i by omega,rows]
  · rw [List.drop_eq_nil_of_le (by omega)]

private def Index.offset (idx : Index since) (stop : Nat) : Nat :=
  let row := idx.row
  let test := fun i => (row i).head?.all (fun s => since s < stop)
  if since idx.source.latest < stop then 0 else Threshold.least test idx.rows.size

/-- States starting strictly before the exclusive bound, newest first. -/
def Index.before (idx : Index since) (stop : Nat) : List S :=
  idx.row (idx.offset stop)

private def pass (since : S → Nat) (stop : Nat) (xs : List S) (i : Nat) :=
  ∀ s, xs[i]? = some s → since s < stop

private theorem pass_mono (xs : List S) (stop : Nat)
    (sorted : xs.Pairwise (fun x y => since y < since x)) {i j : Nat}
    (hit : pass since stop xs i) (le : i ≤ j) : pass since stop xs j := by
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact hit
  intro x hx
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hi := Nat.lt_trans lt hj
  exact Nat.lt_trans (List.pairwise_iff_getElem.mp sorted i j hi hj lt)
    (hit _ (List.getElem?_eq_getElem hi))

private theorem seek_spec (stop : Nat) :
    ∃ i, log.index.before stop = log.entries.drop i ∧
      pass since stop log.entries i ∧
      ∀ j, pass since stop log.entries j → i ≤ j := by
  let xs := log.entries
  let row := log.index.row
  let test := fun i => (row i).head?.all (fun s => since s < stop)
  have sz : log.index.rows.size = xs.length := by
    simpa only [index,Array.size_reverse,Array.size_empty,Nat.zero_add] using (build_spec xs #[]).1
  have eq (i : Nat) : row i = xs.drop i := log.index_row i
  have check (i : Nat) : test i ↔ pass since stop xs i := by
    unfold test pass
    rw [eq,List.head?_drop]
    cases xs[i]? <;> simp
  have top : pass since stop xs log.index.rows.size := by
    intro s h
    rw [List.getElem?_eq_none (show xs.length ≤ log.index.rows.size from Nat.le_of_eq sz.symm)] at h
    contradiction
  unfold Index.before Index.offset
  dsimp only
  split
  · rename_i live
    refine ⟨0,eq 0,?_,fun _ _ => Nat.zero_le _⟩
    simpa [pass,entries] using (show since log.latest < stop from live)
  exact ⟨_,eq _,Threshold.least_spec test _ check (pass_mono xs stop log.entries_ordered) _ top⟩

private theorem skip (xs : List S) (stop i : Nat) (hit : pass since stop xs i)
    (least : ∀ j, pass since stop xs j → i ≤ j) :
    xs.drop i = xs.dropWhile (fun s => stop ≤ since s) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have := hit x (by simp)
      simp [Nat.not_le.mpr this]
  | succ i ih =>
    cases xs with
    | nil => have := least 0 (by simp [pass]); omega
    | cons x xs =>
      have late : stop ≤ since x := by
        apply Nat.le_of_not_gt
        intro h
        have := least 0 (by simp [pass,h])
        omega
      have tail : pass since stop xs i := by simpa [pass] using hit
      have minimal : ∀ j, pass since stop xs j → i ≤ j := by
        intro j hj
        have := least (j+1) (by simpa [pass] using hj)
        omega
      rw [List.drop_succ_cons,List.dropWhile_cons,ite_eq_left (by simpa using late)]
      exact ih xs tail minimal

theorem index_before (stop : Nat) :
    log.index.before stop = log.entries.dropWhile (fun s => stop ≤ since s) := by
  obtain ⟨i,eq,hit,least⟩ := log.seek_spec stop
  exact eq.trans (skip _ _ i hit least)

private def Index.branchAt (idx : Index since) (i : Nat) :=
  ofEntries? (idx.row i) (since := since) (by
    rw [← idx.reindex,index_row]
    exact idx.toLog.entries_ordered.sublist (List.drop_sublist _ _))

/-- Seek directly to the last retained state. The result shares the older log. -/
def Index.fork? (idx : Index since) (cut : Nat) : Option (SnapshotLog since) :=
  idx.branchAt (idx.offset (cut+1))

theorem index_fork (cut : Nat) : log.index.fork? cut = log.fork? cut := by
  have eq := log.index_before (cut+1)
  unfold Index.before at eq
  simp only [Index.fork?,Index.branchAt,eq,fork?]

private theorem build_drop (xs : List S) (i : Nat) :
    let rows := (build xs #[]).reverse
    rows.extract 0 (rows.size - i) = (build (xs.drop i) #[]).reverse := by
  induction xs generalizing i with
  | nil => simp [build]
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [build_cons,Array.size_push,Nat.add_sub_add_right,List.drop_succ_cons]
      rw [Array.extract_push_of_le (Nat.sub_le _ _)]
      exact ih i

private def Index.prefix (idx : Index since) (i : Nat) :=
  if i = 0 then idx.rows else idx.rows.extract 0 (idx.rows.size - i)

private theorem Index.prefix_eq (idx : Index since) (i : Nat) :
    idx.prefix i = (build (idx.row i) #[]).reverse := by
  rw [← idx.reindex,Index.prefix,index_row]
  split
  · subst i; simp [index]
  exact build_drop _ i

private theorem Index.prefix_branch (idx : Index since) {i : Nat} {branch : SnapshotLog since}
    (ok : idx.branchAt i = some branch) :
    idx.prefix i = (build branch.entries #[]).reverse := by
  unfold branchAt at ok
  rw [idx.prefix_eq,entries_ofEntries ok]

/-- Retain the index through the cut. A shortened index copies the retained
array entries and shares their snapshot lists. An unchanged index reuses the array. -/
def Index.forkIndexed? (idx : Index since) (cut : Nat) : Option (Index since) :=
  let i := idx.offset (cut+1)
  match h : idx.branchAt i with
  | none => none
  | some branch => some ⟨branch,idx.prefix i,idx.prefix_branch h⟩

theorem index_forkIndexed (cut : Nat) :
    log.index.forkIndexed? cut = (log.fork? cut).map index := by
  rw [← log.index_fork]
  change _ = (log.index.branchAt (log.index.offset (cut+1))).map index
  unfold Index.forkIndexed?
  dsimp only
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i branch h
    conv => rhs; rw [h,Option.map_some]
    exact congrArg some (Index.reindex _).symm

def Index.snapshot? (idx : Index since) (tick : Nat) :=
  (idx.before (tick+1)).head?

theorem index_snapshot (tick : Nat) : log.index.snapshot? tick = log.snapshot? tick := by
  rw [← log.fork_latest tick,← log.index_fork,Index.fork?,Index.branchAt,ofEntries_latest]
  rfl

end Gamelib.SnapshotLog
