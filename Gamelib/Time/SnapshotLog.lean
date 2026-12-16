import Gamelib.Core.Threshold
import Gamelib.Time.Spacetime

namespace Gamelib

/-- A nonempty history of states that take effect at their own start ticks. -/
structure SnapshotLog {S : Type} (since : S → Nat) where
  private mk ::
  latest : S
  private prior : List S
  private ordered : (latest :: prior).Pairwise (fun x y => since y < since x)

namespace SnapshotLog
variable {S E : Type} {since : S → Nat} (log : SnapshotLog since)

def start (first : S) : SnapshotLog since := ⟨first,[],by simp⟩

/-- Reject rewinds. At the same tick only the final state remains observable. -/
def push? (next : S) : Option (SnapshotLog since) :=
  if h : since next < since log.latest then none
  else if eq : since next = since log.latest then
    some ⟨next,log.prior,by simpa [List.pairwise_cons,eq] using log.ordered⟩
  else some ⟨next,log.latest :: log.prior,by
    refine List.pairwise_cons.mpr ⟨?_,log.ordered⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    have := (List.pairwise_cons.mp log.ordered).1 _ m
    omega⟩

def snapshot? (tick : Nat) :=
  (log.latest :: log.prior).find? fun s => since s ≤ tick

/-- Between adjacent ticks the active frame can only change to a new arrival. -/
theorem snapshot_succ (t : Nat) :
    log.snapshot? (t+1) = log.snapshot? t ∨
      ∃ s, log.snapshot? (t+1) = some s ∧ since s = t+1 := by
  unfold snapshot?
  generalize log.latest :: log.prior = xs
  induction xs with
  | nil => exact .inl rfl
  | cons s xs ih =>
    by_cases old : since s ≤ t
    · simp [old,show since s ≤ t+1 by omega]
    by_cases new : since s = t+1
    · exact .inr ⟨s,by simp [new],new⟩
    simpa [old,show ¬since s ≤ t+1 by omega] using ih

theorem snapshot_le {t : Nat} {s : S} (hit : log.snapshot? t = some s) : since s ≤ t := by
  simpa using List.find?_some hit

theorem push_valid (next : S) :
    (log.push? next).isSome ↔ since log.latest ≤ since next := by
  unfold push?
  split <;> (try split) <;> simp <;> omega

theorem snapshot_push {next : S} {updated : SnapshotLog since}
    (ok : log.push? next = some updated) (t : Nat) :
    updated.snapshot? t = if since next ≤ t then some next else log.snapshot? t := by
  unfold push? at ok
  split at ok
  · contradiction
  split at ok <;> cases ok <;> simp [snapshot?,List.find?_cons] <;> split <;> simp_all <;> omega

variable (read : S → Nat → Nat → Timeline Nat E)

private def scan (since : S → Nat) (a : Nat) :
    List S → Nat → Timeline Nat E → Timeline Nat E
  | [], _, acc => acc
  | s :: rest, b, acc =>
    if b ≤ a then acc
    else if b ≤ since s then scan since a rest b acc
    else scan since a rest (since s) (read s (max a (since s)) b ++ acc)

/-- Read each intersecting snapshot once in [a,b). Newer snapshots own their
start ticks. No reader is called before the first snapshot. -/
def events (a b : Nat) := scan read since a (log.latest :: log.prior) b []

private def build : List S → Array (List S) → Array (List S)
  | [], acc => acc
  | x :: xs, acc => build xs (acc.push (x :: xs))

/-- An index for repeated seeks. Each entry shares a suffix of the log. -/
structure Index {S : Type} (since : S → Nat) where
  private mk ::
  private source : SnapshotLog since
  private rows : Array (List S)

  private aligned : rows = (build (source.latest :: source.prior) #[]).reverse

def index : Index since := ⟨log,(build (log.latest :: log.prior) #[]).reverse,rfl⟩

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
  rows.push (next :: updated.prior)

private theorem Index.nextRows_eq (idx : Index since) (next : S) (updated : SnapshotLog since)
    (ok : idx.source.push? next = some updated) :
    idx.nextRows next updated = (build (updated.latest :: updated.prior) #[]).reverse := by
  unfold push? at ok
  split at ok
  · contradiction
  split at ok <;> cases ok <;> simp_all [nextRows,idx.aligned,build_cons]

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

private def Index.row (idx : Index since) (i : Nat) :=
  if i < idx.rows.size then (idx.rows[idx.rows.size - 1 - i]?).getD [] else []

private theorem index_row (i : Nat) :
    log.index.row i = (log.latest :: log.prior).drop i := by
  obtain ⟨sz,_,rows⟩ := build_spec (log.latest :: log.prior) #[]
  simp only [Array.size_empty,Nat.zero_add] at sz rows
  unfold Index.row index
  simp only [Array.size_reverse]
  split
  · rename_i h
    rw [Array.getElem?_reverse (by omega),show (build (log.latest :: log.prior) #[]).size - 1 -
      ((build (log.latest :: log.prior) #[]).size - 1 - i) = i by omega,rows]
  · rw [List.drop_eq_nil_of_le (by omega)]

private def Index.seek (idx : Index since) (stop : Nat) : List S :=
  let row := idx.row
  let test := fun i => (row i).head?.all (fun s => since s < stop)
  row (Threshold.least test idx.rows.size)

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
    ∃ i, log.index.seek stop = (log.latest :: log.prior).drop i ∧
      pass since stop (log.latest :: log.prior) i ∧
      ∀ j, pass since stop (log.latest :: log.prior) j → i ≤ j := by
  let xs := log.latest :: log.prior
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
  exact ⟨_,eq _,Threshold.least_spec test _ check (pass_mono xs stop log.ordered) _ top⟩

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

private theorem seek_eq (stop : Nat) :
    log.index.seek stop = (log.latest :: log.prior).dropWhile (fun s => stop ≤ since s) := by
  obtain ⟨i,eq,hit,least⟩ := log.seek_spec stop
  exact eq.trans (skip _ _ i hit least)

private theorem scan_drop (xs : List S) (stop a b : Nat) (h : b ≤ stop) :
    scan read since a (xs.dropWhile fun s => stop ≤ since s) b [] =
      scan read since a xs b [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i late
      have le := Nat.le_trans h (of_decide_eq_true late)
      rw [ih]
      conv => rhs; rw [scan]
      by_cases empty : b ≤ a
      · cases xs <;> simp [scan,empty]
      simp [empty,le]
    rfl

private theorem snapshot_drop (xs : List S) (cut t : Nat) :
    ((xs.dropWhile fun s => cut+1 ≤ since s).find? fun s => since s ≤ t) =
      xs.find? fun s => since s ≤ min cut t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i h
      simp at h
      simp [ih,show ¬since x ≤ min cut t by omega]
    · rename_i h
      simp at h
      by_cases live : since x ≤ t
      · simp [live,show since x ≤ min cut t by omega]
      simp [live,show ¬since x ≤ min cut t by omega]
      have eq : min cut t = t := by omega
      rw [eq]

private def fromRows (xs : List S) (ok : xs.Pairwise (fun x y => since y < since x)) :
    Option (SnapshotLog since) :=
  match xs with
  | [] => none
  | x :: rest => some ⟨x,rest,ok⟩

/-- Keep commands through the cut tick. Fail if no state has started yet. -/
def fork? (cut : Nat) : Option (SnapshotLog since) :=
  fromRows ((log.latest :: log.prior).dropWhile fun s => cut+1 ≤ since s)
    (log.ordered.sublist (List.dropWhile_sublist _))

/-- Seek directly to the last retained state. The result shares the older log. -/
def Index.fork? (idx : Index since) (cut : Nat) : Option (SnapshotLog since) :=
  fromRows (idx.seek (cut+1)) (by
    rw [← idx.reindex,seek_eq]
    exact idx.toLog.ordered.sublist (List.dropWhile_sublist _))

theorem index_fork (cut : Nat) : log.index.fork? cut = log.fork? cut := by
  simp only [Index.fork?,seek_eq,fork?]

private theorem rows_fork {cut : Nat} {branch : SnapshotLog since}
    (ok : log.fork? cut = some branch) :
    (branch.latest :: branch.prior) =
      (log.latest :: log.prior).dropWhile fun s => cut+1 ≤ since s := by
  unfold fork? fromRows at ok
  split at ok
  · contradiction
  cases ok
  symm
  assumption

theorem fork_snapshot {cut : Nat} {branch : SnapshotLog since}
    (ok : log.fork? cut = some branch) (t : Nat) :
    branch.snapshot? t = log.snapshot? (min cut t) := by
  rw [snapshot?,log.rows_fork ok,snapshot_drop]
  rfl

theorem fork_events {cut : Nat} {branch : SnapshotLog since}
    (ok : log.fork? cut = some branch) (a b : Nat) (past : b ≤ cut+1) :
    branch.events read a b = log.events read a b := by
  rw [events,log.rows_fork ok,scan_drop read _ _ _ _ past]
  rfl

def Index.snapshot? (idx : Index since) (tick : Nat) :=
  (idx.seek (tick+1)).head?

def Index.events (idx : Index since) (reader : S → Nat → Nat → Timeline Nat E) (a b : Nat) :=
  scan reader since a (idx.seek b) b []

theorem index_snapshot (tick : Nat) : log.index.snapshot? tick = log.snapshot? tick := by
  rw [Index.snapshot?,seek_eq,snapshot?]
  generalize log.latest :: log.prior = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases live : since x ≤ tick
    · simp [live,show ¬tick+1 ≤ since x by omega]
    simp [live,show tick+1 ≤ since x by omega,ih]

theorem fork_latest (cut : Nat) :
    (log.fork? cut).map latest = log.snapshot? cut := by
  rw [← log.index_snapshot cut,Index.snapshot?,seek_eq,fork?]
  have aux (xs : List S) (ok : xs.Pairwise (fun x y => since y < since x)) :
      (fromRows xs ok).map latest = xs.head? := by cases xs <;> rfl
  exact aux _ _

theorem index_events (a b : Nat) :
    log.index.events read a b = log.events read a b := by
  rw [Index.events,seek_eq,scan_drop read _ _ _ _ (Nat.le_refl _)]
  rfl

/-- A reader that agrees with per-tick batches on one snapshot also agrees
with point lookups across any number of changes. -/
theorem events_flatMap (a b : Nat) (batch : S → Nat → Timeline Nat E)
    (spec : ∀ s i j, read s i j = (List.range' i (j-i)).flatMap (batch s)) :
    log.events read a b = (List.range' a (b-a)).flatMap fun t =>
      ((log.snapshot? t).map (fun s => batch s t)).getD [] := by
  let atTime := fun (xs : List S) t =>
    ((xs.find? fun s => since s ≤ t).map (fun s => batch s t)).getD []
  suffices aux : ∀ xs stop acc, scan read since a xs stop acc =
      (List.range' a (stop-a)).flatMap (atTime xs) ++ acc by
    simpa only [List.append_nil,atTime,events,snapshot?] using aux (log.latest :: log.prior) b []
  intro xs
  induction xs with
  | nil => simp [scan,atTime]
  | cons s xs ih =>
    intro stop acc
    rw [scan]
    by_cases empty : stop ≤ a
    · simp [empty,show stop-a = 0 by omega]
    rw [ite_eq_right empty]
    have early (j : Nat) (le : j ≤ since s) :
        (List.range' a (j-a)).flatMap (atTime (s :: xs)) =
          (List.range' a (j-a)).flatMap (atTime xs) := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro t mem
      simp [List.mem_range'] at mem
      simp [atTime,show ¬ since s ≤ t by omega]
    split
    · rename_i h
      rw [ih,early stop h]
    have parts := List.range'_append_1 (s := a) (m := since s-a) (n := stop-max a (since s))
    rw [show a+(since s-a) = max a (since s) by omega,
      show since s-a+(stop-max a (since s)) = stop-a by omega] at parts
    rw [ih,spec,← parts,List.flatMap_append,early _ (Nat.le_refl _),List.append_assoc]
    congr 2
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t mem
    simp [List.mem_range'] at mem
    simp [atTime,show since s ≤ t by omega]

variable (batch : S → Nat → Timeline Nat E)
    (exactAt : ∀ s a b t, (read s a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then batch s t else [])

include exactAt in
private theorem scan_at (a t : Nat) (xs : List S) (b : Nat) (acc : Timeline Nat E) :
    (scan read since a xs b acc).filter (·.atTime == t) =
      (if a ≤ t ∧ t < b then
        ((xs.find? fun s => since s ≤ t).map (fun s => batch s t)).getD [] else []) ++
      acc.filter (·.atTime == t) := by
  induction xs generalizing b acc with
  | nil => simp [scan]
  | cons s xs ih =>
    rw [scan,List.find?_cons]
    by_cases empty : b ≤ a
    · simp [empty,show ¬(a ≤ t ∧ t < b) by omega]
    rw [ite_eq_right empty]
    split
    · rw [ih]
      by_cases hit : a ≤ t ∧ t < b
      · simp [hit,show ¬ since s ≤ t by omega]
      simp [hit]
    rw [ih,List.filter_append,exactAt]
    by_cases live : since s ≤ t
    · simp [live,show ¬t < since s by omega,Nat.max_le]
    · simp [live,Nat.max_le,show t < since s by omega]
      by_cases h : t < b <;> simp [h] <;> omega

include exactAt in
theorem events_at (a b t : Nat) :
    (log.events read a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then ((log.snapshot? t).map (fun s => batch s t)).getD [] else [] := by
  simp only [events,scan_at read batch exactAt,List.filter_nil,List.append_nil,snapshot?]

include exactAt in
theorem events_inside (a b : Nat) (x : Timed Nat E) (mem : x ∈ log.events read a b) :
    a ≤ x.atTime ∧ x.atTime < b := by
  have hit : x ∈ (log.events read a b).filter (·.atTime == x.atTime) := by simp [mem]
  rw [log.events_at read batch exactAt] at hit
  split at hit
  · assumption
  · contradiction

variable (ordered : ∀ s a b, (read s a b).Pairwise fun x y => x.atTime ≤ y.atTime)

include exactAt ordered in
theorem events_ordered (a b : Nat) :
    (log.events read a b).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  have inside (s : S) (i j : Nat) (x : Timed Nat E) (mem : x ∈ read s i j) :
      i ≤ x.atTime ∧ x.atTime < j := by
    have hit : x ∈ (read s i j).filter (·.atTime == x.atTime) := by simp [mem]
    rw [exactAt] at hit
    split at hit
    · assumption
    · contradiction
  suffices aux : ∀ (xs : List S) (stop : Nat) (acc : Timeline Nat E),
      (∀ x ∈ acc, stop ≤ x.atTime) →
      acc.Pairwise (fun x y => x.atTime ≤ y.atTime) →
      (scan read since a xs stop acc).Pairwise (fun x y => x.atTime ≤ y.atTime) from
    aux _ b [] (by simp) .nil
  intro xs
  induction xs with
  | nil => exact fun _ _ _ h => h
  | cons s xs ih =>
    intro stop acc later sorted
    rw [scan]
    split
    · exact sorted
    split
    · exact ih _ _ later sorted
    apply ih
    · intro x mem
      rcases List.mem_append.mp mem with m|m
      · have := inside _ _ _ _ m
        omega
      · have := later _ m
        omega
    refine List.pairwise_append.mpr ⟨ordered ..,sorted,?_⟩
    intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (inside _ _ _ _ mx).2) (later _ my)

include exactAt ordered in
theorem events_append (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    log.events read a b ++ log.events read b c = log.events read a c := by
  have ord := log.events_ordered read batch exactAt ordered
  have bound := log.events_inside read batch exactAt
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨ord ..,ord ..,?_⟩) (ord ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (bound _ _ _ mx).2) (bound _ _ _ my).1
  · intro t
    simp only [List.filter_append,log.events_at read batch exactAt]
    by_cases h : t < b
    · simp [h,show ¬b ≤ t by omega,show t < c by omega]
    · simp [h,show a ≤ t by omega,show b ≤ t by omega]

end SnapshotLog
end Gamelib
