import Gamelib.Time.Schedule.Debounce.Indexed
import Gamelib.Time.Order

/-! Carry cooldowns across chronological batches of input or sound triggers. -/

namespace Gamelib.Timeline

/-- Store the last accepted tick per key and the last input tick across all keys.
Start with `{}`. Equal ticks may straddle two batches. -/
structure Debouncer (K : Type) [DecidableEq K] [Hashable K] where
  private table : Std.HashMap K Nat := ∅
  through : Option Nat := none

namespace Debouncer

variable {E K : Type} [DecidableEq K] [Hashable K] (s : Debouncer K)
  (key : E → K) (gap : Nat)

/-- Number of keys with a retained timestamp, including expired cooldowns. -/
def size := s.table.size

/-- Last accepted tick for a key, if its record has been retained. -/
def lastAccepted? (k : K) := s.table[k]?

@[simp] theorem lastAccepted?_empty (k : K) :
    ({} : Debouncer K).lastAccepted? k = none := by
  simp [lastAccepted?]

/-- Rebuild the table from cooldowns that are still active at the last input tick.
This scans the table. Use between batches, keeping the same gap or a shorter one.
A longer gap could require a discarded timestamp. -/
def prune (gap : Nat) : Debouncer K :=
  let live := s.table.toList.filter fun row => s.through.getD 0 < row.2 + gap
  {s with table := Std.HashMap.ofList live}

@[simp] theorem through_prune : (s.prune gap).through = s.through := rfl

theorem size_prune_le : (s.prune gap).size ≤ s.size := by
  unfold size prune
  exact Nat.le_trans Std.HashMap.size_ofList_le
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq Std.HashMap.length_toList))

theorem lastAccepted?_prune (k : K) :
    (s.prune gap).lastAccepted? k =
      (s.lastAccepted? k).filter (fun t => s.through.getD 0 < t + gap) := by
  let rows := s.table.toList.filter fun row => decide (s.through.getD 0 < row.2 + gap)
  have mem (v : Nat) : (k,v) ∈ rows ↔
      (s.lastAccepted? k).filter (fun t => s.through.getD 0 < t + gap) = some v := by
    simp [rows,Std.HashMap.mem_toList_iff_getElem?_eq_some,lastAccepted?,Option.filter_eq_some_iff]
  change (Std.HashMap.ofList rows)[k]? = _
  cases h : (s.lastAccepted? k).filter (fun t => s.through.getD 0 < t + gap) with
  | some v =>
    exact Std.HashMap.getElem?_ofList_of_mem (by simp)
      (Std.HashMap.distinct_keys_toList.sublist List.filter_sublist) ((mem v).mpr h)
  | none =>
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    rw [Bool.eq_false_iff]
    intro present
    obtain ⟨⟨a,v⟩,row,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
    change a = k at eq
    subst a
    simp [h] at mem
    exact mem v row

/-- Reject a whole batch if its clock goes backwards. Return only newly
accepted events. Suppressed events advance the input clock but leave their
key's cooldown unchanged. Use the same key projection and gap across batches
to reproduce filtering the combined input. -/
def push (xs : Timeline Nat E) : Option (Debouncer K × Timeline Nat E) :=
  if TimeOrder.checkFrom Timed.atTime (s.through.getD 0) xs then
    let out := debounceFrom key gap s.table xs
    some (⟨out.1,(xs.getLast?.map Timed.atTime).or s.through⟩,out.2)
  else none

/-- Pruning preserves acceptance and every emitted event in any subsequent
batch with the same or a shorter cooldown. This includes rejected batches. -/
theorem push_prune {retention : Nat} (within : gap ≤ retention) (xs : Timeline Nat E) :
    ((s.prune retention).push key gap xs).map Prod.snd =
      (s.push key gap xs).map Prod.snd := by
  have agree (k : K) (t : Nat) (le : s.through.getD 0 ≤ t) :
      ((s.prune retention).lastAccepted? k).any (fun u => t < u + gap) =
      (s.lastAccepted? k).any (fun u => t < u + gap) := by
    rw [lastAccepted?_prune]
    cases s.lastAccepted? k with
    | none => rfl
    | some u =>
      by_cases live : s.through.getD 0 < u + retention
      · simp [live]
      · simp [live,show ¬ t < u + gap by omega]
  unfold push
  rw [through_prune]
  split
  · rename_i ok
    exact congrArg some (debounceFrom_congr key gap _ _ _ xs agree ((TimeOrder.checkFrom_iff _ _ _).mp ok).1)
  · rfl

theorem push_isSome_iff (xs : Timeline Nat E) :
    (s.push key gap xs).isSome ↔
      (∀ x ∈ xs, s.through.getD 0 ≤ x.atTime) ∧
      xs.Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  simp [push,TimeOrder.checkFrom_iff]

@[simp] theorem push_nil : s.push key gap [] = some (s,[]) := by
  simp [push,TimeOrder.checkFrom,debounceFrom]

theorem through_push {xs : Timeline Nat E} {next : Debouncer K} {out : Timeline Nat E}
    (ok : s.push key gap xs = some (next,out)) :
    next.through = (xs.getLast?.map Timed.atTime).or s.through := by
  unfold push at ok
  split at ok
  · cases ok
    rfl
  · contradiction

/-- Only accepted events update a key's timestamp. -/
theorem lastAccepted?_push {xs : Timeline Nat E} {next : Debouncer K} {out : Timeline Nat E}
    (ok : s.push key gap xs = some (next,out)) (k : K) :
    next.lastAccepted? k =
      ((out.reverse.find? (fun e => key e.event == k)).map Timed.atTime).or (s.lastAccepted? k) := by
  unfold push at ok
  split at ok
  · cases ok
    exact debounceFrom_last key gap s.table xs k
  · contradiction

/-- Equal clocks and per-key timestamps give the same output or rejection. -/
theorem push_congr {other : Debouncer K} (clock : s.through = other.through)
    (same : ∀ k, s.lastAccepted? k = other.lastAccepted? k) (xs : Timeline Nat E) :
    (s.push key gap xs).map Prod.snd = (other.push key gap xs).map Prod.snd := by
  unfold push
  rw [clock]
  split
  · rename_i ok
    apply congrArg some
    apply debounceFrom_congr key gap _ _ (other.through.getD 0) xs _
      ((TimeOrder.checkFrom_iff _ _ _).mp ok).1
    intro k t _
    exact congrArg (Option.any (fun u => t < u + gap)) (same k)
  · rfl

theorem through_mono {xs : Timeline Nat E} {next : Debouncer K} {out : Timeline Nat E}
    (ok : s.push key gap xs = some (next,out)) :
    s.through.getD 0 ≤ next.through.getD 0 := by
  rw [s.through_push key gap ok]
  cases h : xs.getLast? with
  | none => exact Nat.le_refl _
  | some x =>
    have order := (s.push_isSome_iff key gap xs).mp (Option.isSome_of_eq_some ok)
    exact order.1 x (List.mem_of_getLast? h)

private theorem check_append (prior : Option Nat) (xs ys : Timeline Nat E) :
    TimeOrder.checkFrom Timed.atTime (prior.getD 0) (xs ++ ys) =
      (TimeOrder.checkFrom Timed.atTime (prior.getD 0) xs &&
       TimeOrder.checkFrom Timed.atTime (((xs.getLast?.map Timed.atTime).or prior).getD 0) ys) := by
  induction xs generalizing prior with
  | nil => simp [TimeOrder.checkFrom]
  | cons x xs ih =>
    have step := ih (some x.atTime)
    cases xs <;> simp [TimeOrder.checkFrom,Bool.and_assoc,List.getLast?_cons] at step ⊢ <;> rw [step]

/-- Joining batches gives the same result as threading the state, including
rejection at the boundary and the order of simultaneous triggers. -/
theorem push_append (xs ys : Timeline Nat E) :
    s.push key gap (xs ++ ys) =
      (s.push key gap xs).bind fun left =>
        (left.1.push key gap ys).map fun right => (right.1,left.2 ++ right.2) := by
  simp only [push,check_append,List.getLast?_append,Option.map_or,Option.or_assoc,
    debounceFrom_append]
  cases TimeOrder.checkFrom Timed.atTime (s.through.getD 0) xs <;> simp

/-- An ordered batch from a fresh state gives the same output as offline filtering. -/
theorem push_start (xs : Timeline Nat E)
    (ordered : xs.Pairwise (fun a b => a.atTime ≤ b.atTime)) :
    (({} : Debouncer K).push key gap xs).map Prod.snd = some (debounce key gap xs) := by
  have ok := (TimeOrder.check_iff Timed.atTime xs).mpr ordered
  unfold TimeOrder.check at ok
  simp [push,ok,debounceFrom_eq key gap xs ordered,debounceIndexed_eq]

private def collect (key : E → K) (gap : Nat) (state : Debouncer K)
    (rev : Timeline Nat E) : List (Timeline Nat E) → Option (Debouncer K × Timeline Nat E)
  | [] => some (state,rev.reverse)
  | batch :: rest =>
    match state.push key gap batch with
    | none => none
    | some (next,out) => collect key gap (next.prune gap) (out.reverseAux rev) rest

/-- Process chronological batches and prune after each batch, including empty
ones. An empty list of batches keeps the original state. A backward timestamp
rejects the entire request. The returned state retains only the timestamps
needed for this gap or a shorter one after the last cleanup. -/
def pushBatches (batches : List (Timeline Nat E)) :=
  collect key gap s [] batches

private theorem collect_resume (rev : Timeline Nat E)
    (batches : List (Timeline Nat E)) (tail : Timeline Nat E) :
    ((collect key gap s rev batches).bind fun r =>
      (r.1.push key gap tail).map fun t => r.2 ++ t.2) =
    (s.push key gap (batches.flatten ++ tail)).map (fun r => rev.reverse ++ r.2) := by
  induction batches generalizing s rev with
  | nil => simp [collect]
  | cons batch rest ih =>
    rw [List.flatten_cons,List.append_assoc,push_append,collect]
    cases s.push key gap batch with
    | none => rfl
    | some r =>
      obtain ⟨next,out⟩ := r
      rw [ih,List.reverseAux_eq,List.reverse_append,List.reverse_reverse]
      have same := next.push_prune key gap (Nat.le_refl gap) (rest.flatten ++ tail)
      have eq := congrArg (Option.map (fun ys => rev.reverse ++ out ++ ys)) same
      simpa [Option.map_map,Function.comp_def] using eq

/-- A later batch can resume from the pruned state. The combined output and
rejection behavior match one uninterrupted pass at the same gap. -/
theorem pushBatches_resume (batches : List (Timeline Nat E)) (tail : Timeline Nat E) :
    ((s.pushBatches key gap batches).bind fun r =>
      (r.1.push key gap tail).map fun t => r.2 ++ t.2) =
    (s.push key gap (batches.flatten ++ tail)).map Prod.snd := by
  simpa [pushBatches] using s.collect_resume key gap [] batches tail

/-- Repeated cleanup gives the same accepted events or rejection as processing
all inputs in one batch. The final tables may differ by expired records. -/
theorem pushBatches_output (batches : List (Timeline Nat E)) :
    (s.pushBatches key gap batches).map Prod.snd =
      (s.push key gap batches.flatten).map Prod.snd := by
  have h := s.pushBatches_resume key gap batches []
  cases eq : s.pushBatches key gap batches <;> simpa [eq] using h

end Debouncer
end Gamelib.Timeline
