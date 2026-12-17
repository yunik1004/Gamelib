import Gamelib.Time.SnapshotLog.Index
import Gamelib.Time.Spacetime.Order

/-! Query half-open event ranges on plain and indexed snapshot histories. -/

namespace Gamelib
namespace SnapshotLog
variable {S E : Type} {since : S → Nat} (log : SnapshotLog since)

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
def events (a b : Nat) := scan read since a log.entries b []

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

theorem fork_events {cut : Nat} {branch : SnapshotLog since}
    (ok : log.fork? cut = some branch) (a b : Nat) (past : b ≤ cut+1) :
    branch.events read a b = log.events read a b := by
  rw [events,log.entries_fork ok,scan_drop read _ _ _ _ past]
  rfl

def Index.events (idx : Index since) (reader : S → Nat → Nat → Timeline Nat E) (a b : Nat) :=
  scan reader since a (idx.before b) b []

theorem index_events (a b : Nat) :
    log.index.events read a b = log.events read a b := by
  rw [Index.events,index_before,scan_drop read _ _ _ _ (Nat.le_refl _)]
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
    simpa only [List.append_nil,atTime,events,snapshot_eq] using aux log.entries b []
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
  simp only [events,scan_at read batch exactAt,List.filter_nil,List.append_nil,snapshot_eq]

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
