import Gamelib.Time.Schedule.Debounce
import Std.Data.HashMap

/-! Debounce a timeline with one timestamp per key in a hash table. -/

namespace Gamelib.Timeline

variable {E K : Type} [DecidableEq K] [Hashable K] (key : E → K) (gap : Nat)

private def indexedStep (acc : Std.HashMap K Nat × Timeline Nat E) (e : Timed Nat E) :=
  let k := key e.event
  if acc.1[k]?.any (fun t => e.atTime < t + gap) then acc
  else (acc.1.insert k e.atTime,e :: acc.2)

/-- Process events in input order without sorting or checking timestamps. The
table holds the last accepted tick per key. Pass the returned table to the next
batch and keep the same key function and gap across batches. -/
def debounceFrom (table : Std.HashMap K Nat) (xs : Timeline Nat E) :
    Std.HashMap K Nat × Timeline Nat E :=
  let result := xs.foldl (indexedStep key gap) (table,[])
  (result.1,result.2.reverse)

private theorem fold_extend (table : Std.HashMap K Nat) (xs out tail : Timeline Nat E) :
    xs.foldl (indexedStep key gap) (table,out ++ tail) =
      let result := xs.foldl (indexedStep key gap) (table,out)
      (result.1,result.2 ++ tail) := by
  induction xs generalizing table out with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons,indexedStep]
    split
    · exact ih table out
    · exact ih (table.insert (key e.event) e.atTime) (e :: out)

/-- Splitting the stream preserves the final table and all accepted events,
even when the split falls between simultaneous events. -/
theorem debounceFrom_append (table : Std.HashMap K Nat) (xs ys : Timeline Nat E) :
    debounceFrom key gap table (xs ++ ys) =
      let left := debounceFrom key gap table xs
      let right := debounceFrom key gap left.1 ys
      (right.1,left.2 ++ right.2) := by
  simp only [debounceFrom,List.foldl_append]
  cases h : xs.foldl (indexedStep key gap) (table,[]) with
  | mk t out =>
    have extend := fold_extend key gap t ys [] out
    simp only [List.nil_append] at extend
    simp only [extend,List.reverse_append]

private theorem debounceFrom_singleton (table : Std.HashMap K Nat) (x : Timed Nat E) :
    debounceFrom key gap table [x] =
      if table[key x.event]?.any (fun t => x.atTime < t + gap) then (table,[])
      else (table.insert (key x.event) x.atTime,[x]) := by
  simp only [debounceFrom,List.foldl_cons,List.foldl_nil,indexedStep]
  split <;> rfl

/-- The table records the last accepted event for each key in input order.
A key with no accepted event retains its previous timestamp. -/
theorem debounceFrom_last (table : Std.HashMap K Nat) (xs : Timeline Nat E) (k : K) :
    (debounceFrom key gap table xs).1[k]? =
      (((debounceFrom key gap table xs).2.reverse.find? (fun e => key e.event == k)).map
        Timed.atTime).or table[k]? := by
  induction xs generalizing table with
  | nil => rfl
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl,debounceFrom_append]
    simp only [List.reverse_append,List.find?_append,Option.map_or,Option.or_assoc,ih]
    congr 1
    rw [debounceFrom_singleton]
    split
    · rfl
    · by_cases h : key x.event = k <;> simp [Std.HashMap.getElem?_insert,h]

/-- Tables that block the same keys at and after the lower bound accept the
same events in this batch. Their stored timestamps can still differ. -/
theorem debounceFrom_congr (a b : Std.HashMap K Nat) (low : Nat) (xs : Timeline Nat E)
    (agree : ∀ (k : K) t, low ≤ t → a[k]?.any (fun u => t < u + gap) =
      b[k]?.any (fun u => t < u + gap))
    (later : ∀ x ∈ xs, low ≤ x.atTime) :
    (debounceFrom key gap a xs).2 = (debounceFrom key gap b xs).2 := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨now,rest⟩ := List.forall_mem_cons.mp later
    rw [show x :: xs = [x] ++ xs from rfl,debounceFrom_append,debounceFrom_append]
    simp only [debounceFrom_singleton,agree _ _ now]
    split
    · exact congrArg ([] ++ ·) (ih a b agree rest)
    · apply congrArg ([x] ++ ·)
      apply ih _ _ _ rest
      intro k t ht
      rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact agree k t ht

/-- Sort by tick, preserving input order on ties. Keep a key's first event
and accept it again once the gap since its last accepted event has elapsed.
Suppressed events leave the stored timestamp unchanged. -/
def debounceIndexed (xs : Timeline Nat E) : Timeline Nat E :=
  let sorted := xs.mergeSort fun a b => a.atTime ≤ b.atTime
  (debounceFrom key gap ∅ sorted).2

theorem debounceFrom_eq (xs : Timeline Nat E)
    (ordered : xs.Pairwise (fun a b => a.atTime ≤ b.atTime)) :
    (debounceFrom key gap ∅ xs).2 = debounceIndexed key gap xs := by
  have sorted : xs.mergeSort Timed.noLater = xs :=
    List.mergeSort_of_pairwise (by simpa [Timed.noLater] using ordered)
  change _ = (debounceFrom key gap ∅ (xs.mergeSort Timed.noLater)).2
  rw [sorted]

theorem debounceIndexed_eq (xs : Timeline Nat E) :
    debounceIndexed key gap xs = debounce key gap xs := by
  let step := fun (acc : List (K × Nat) × Timeline Nat E) (e : Timed Nat E) =>
    let k := key e.event
    if acc.1.any (fun (other,t) => other == k && e.atTime < t + gap) then acc
    else ((k,e.atTime) :: acc.1.filter (·.1 != k),e :: acc.2)
  have agree (events : Timeline Nat E) (table : Std.HashMap K Nat)
      (rows : List (K × Nat)) (out : Timeline Nat E)
      (same : ∀ k t, table[k]? = some t ↔ (k,t) ∈ rows) :
      (events.foldl (indexedStep key gap) (table,out)).2 =
        (events.foldl step (rows,out)).2 := by
    induction events generalizing table rows out with
    | nil => rfl
    | cons e es ih =>
      have test : table[key e.event]?.any (fun t => e.atTime < t + gap) =
          rows.any (fun (other,t) => other == key e.event && e.atTime < t + gap) := by
        apply Bool.eq_iff_iff.mpr
        simp [Option.any_eq_true,List.any_eq_true,same,and_left_comm]
      simp only [List.foldl_cons,indexedStep,step,test]
      split
      · exact ih _ _ _ same
      · apply ih
        intro k t
        by_cases eq : key e.event = k <;>
          simp [Std.HashMap.getElem?_insert,eq,same] <;> grind
  exact congrArg List.reverse (agree (xs.mergeSort fun a b => a.atTime ≤ b.atTime)
    ∅ [] [] (by simp))

end Gamelib.Timeline
