import Gamelib.Core.Grouping.Hashed
import Std.Data.HashMap

/-! Compare two diagnostic lists by occurrence or key, independently of a game system. -/

namespace Gamelib

/-- Changes in the multiplicities of snapshot diagnostics. A removed entry
means the check stopped reporting it. The cause may be a rule change. -/
structure IssueDelta (D : Type) where
  added : List D
  removed : List D
  deriving Repr, DecidableEq

namespace IssueDelta
variable {D : Type}

private def excess [DecidableEq D] (xs ys : List D) := ys.foldl List.erase xs

section
variable {K : Type} [DecidableEq K] (key : D → K)

private def excessBy (xs ys : List D) :=
  ys.foldl (fun rest y => rest.eraseP (fun x => key y == key x)) xs

-- Keep the skipped prefix reversed. The next cancellation for this key
-- can resume at the remaining suffix, including when it is empty.
private def consume (k : K) (acc : List D) : List D → List D × List D
  | [] => (acc, [])
  | x :: xs =>
    if k == key x then (acc, xs) else consume k (x :: acc) xs

private theorem consume_spec (k : K) (acc xs : List D) (skip : ∀ x ∈ acc, k ≠ key x) :
    let out := consume key k acc xs
    (∀ x ∈ out.1, k ≠ key x) ∧
      out.1.reverse ++ out.2 = acc.reverse ++ xs.eraseP (fun x => k == key x) := by
  induction xs generalizing acc with
  | nil => exact ⟨skip,rfl⟩
  | cons x xs ih =>
    by_cases hit : k = key x
    · simpa [consume,hit] using skip
    · simpa [consume,hit,List.eraseP_cons] using
        ih (x :: acc) (by simp [hit]; exact skip)

private def cancelRuns (prev : Option K) (acc xs : List D) : List D → List D
  | [] => acc.reverseAux xs
  | y :: ys =>
    let k := key y
    let rest := if acc.isEmpty || prev == some k then consume key k acc xs
      else consume key k [] (acc.reverseAux xs)
    cancelRuns (some k) rest.1 rest.2 ys

private theorem cancelRuns_eq (prev : Option K) (acc xs ys : List D)
    (skip : ∀ x ∈ acc, prev ≠ some (key x)) :
    cancelRuns key prev acc xs ys = excessBy key (acc.reverse ++ xs) ys := by
  induction ys generalizing prev acc xs with
  | nil => simp [cancelRuns,excessBy]
  | cons y ys ih =>
    rw [cancelRuns]
    simp only [excessBy,List.foldl_cons]
    split
    · rename_i same
      have missing : ∀ x ∈ acc, key y ≠ key x := by
        simp only [Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq] at same
        grind
      obtain ⟨next,eq⟩ := consume_spec key (key y) acc xs missing
      rw [ih _ _ _ (by simpa using next),eq,List.eraseP_append_right xs
        (by simpa using missing)]
      rfl
    · obtain ⟨next,eq⟩ := consume_spec key (key y) [] (acc.reverseAux xs) (by simp)
      rw [ih _ _ _ (by simpa using next),eq]
      simp [List.reverseAux_eq,excessBy]

private def excessRuns (xs ys : List D) := cancelRuns key none [] xs ys

@[csimp] private theorem excessBy_eq_runs : @excessBy = @excessRuns := by
  funext D K inst key xs ys
  exact (cancelRuns_eq key none [] xs ys (by simp)).symm

private def plainRuns [DecidableEq D] (xs ys : List D) := excessRuns id xs ys

@[csimp] private theorem excess_eq_runs : @excess = @plainRuns := by
  funext D inst xs ys
  unfold plainRuns
  rw [← excessBy_eq_runs]
  simp only [excessBy,excess,id_eq]
  exact congrArg (fun f => ys.foldl f xs) (funext fun l => funext fun x => List.erase_eq_eraseP x l)

end

variable [DecidableEq D]

private theorem count_excess (xs ys : List D) (d : D) :
    (excess xs ys).count d = xs.count d - ys.count d := by
  unfold excess
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,ih,List.count_erase,List.count_cons]
    omega

private theorem excess_sublist (xs ys : List D) : (excess xs ys).Sublist xs := by
  unfold excess
  induction ys generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons y ys ih => exact (ih (xs.erase y)).trans List.erase_sublist

/-- Cancel matching occurrences one at a time, starting with the first.
Additions retain destination order and removals retain source order. -/
def between (before after : List D) : IssueDelta D :=
  ⟨excess after before,excess before after⟩

theorem added_count (before after : List D) (d : D) :
    (between before after).added.count d = after.count d - before.count d :=
  count_excess _ _ _

theorem removed_count (before after : List D) (d : D) :
    (between before after).removed.count d = before.count d - after.count d :=
  count_excess _ _ _

theorem order (before after : List D) :
    (between before after).added.Sublist after ∧ (between before after).removed.Sublist before :=
  ⟨excess_sublist _ _,excess_sublist _ _⟩

theorem added_nil (before after : List D) :
    (between before after).added = [] ↔ ∀ d, after.count d ≤ before.count d := by
  simp only [List.eq_nil_iff_forall_not_mem,← List.count_eq_zero,added_count,Nat.sub_eq_zero_iff_le]

theorem removed_nil (before after : List D) :
    (between before after).removed = [] ↔ ∀ d, before.count d ≤ after.count d :=
  added_nil after before

/-- Suppress an unchanged snapshot. Either an addition or a removal warrants a report. -/
def toOption (delta : IssueDelta D) : Option (IssueDelta D) :=
  if delta.added.isEmpty && delta.removed.isEmpty then none else some delta

/-- Reordering alone produces no report. -/
def report (before after : List D) : Option (IssueDelta D) :=
  (between before after).toOption

theorem report_none (before after : List D) :
    report before after = none ↔ ∀ d, before.count d = after.count d := by
  simp [report,toOption,added_nil,removed_nil]
  exact ⟨fun h d => Nat.le_antisymm (h.2 d) (h.1 d),
    fun h => ⟨fun d => Nat.le_of_eq (h d).symm,fun d => Nat.le_of_eq (h d)⟩⟩

end IssueDelta
end Gamelib

namespace Gamelib.IssueDelta
variable {D K : Type} [DecidableEq K] (key : D → K)

private theorem excessBy_map (xs ys : List D) :
    (excessBy key xs ys).map key = excess (xs.map key) (ys.map key) := by
  unfold excessBy excess
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons,List.map_cons,ih,List.erase_eq_eraseP,List.eraseP_map]
    rfl

private theorem excessBy_sublist (xs ys : List D) : (excessBy key xs ys).Sublist xs := by
  unfold excessBy
  induction ys generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons y ys ih => exact (ih _).trans List.eraseP_sublist

/-- Cancel the earliest matching occurrence by key. Preserve the original
records so reports can include locations and other fields outside the key. -/
def betweenBy (before after : List D) : IssueDelta D :=
  ⟨excessBy key after before,excessBy key before after⟩

theorem betweenBy_order (before after : List D) :
    (betweenBy key before after).added.Sublist after ∧
      (betweenBy key before after).removed.Sublist before :=
  ⟨excessBy_sublist _ _ _,excessBy_sublist _ _ _⟩

/-- Projecting after cancellation gives exactly the same ordered keys as
projecting both snapshots first. -/
theorem betweenBy_map (before after : List D) :
    let delta := betweenBy key before after
    IssueDelta.mk (delta.added.map key) (delta.removed.map key) =
      between (before.map key) (after.map key) := by
  simp [betweenBy,between,excessBy_map]

private theorem eraseKey (xs : List D) (y : D) (k : K) :
    (xs.eraseP (fun x => key y == key x)).filter (fun x => key x == k) =
      (xs.filter (fun x => key x == k)).drop (if key y == k then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : key y = key x <;> by_cases hit : key x = k <;>
      simp [List.eraseP_cons,eq,hit,ih] <;> grind

private theorem excessBy_filter (xs ys : List D) (k : K) :
    (excessBy key xs ys).filter (fun x => key x == k) =
      (xs.filter (fun x => key x == k)).drop ((ys.map key).count k) := by
  unfold excessBy
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,ih,eraseKey,List.drop_drop,List.map_cons,List.count_cons,Nat.add_comm]

/-- For each key, retain the suffix of unmatched destination records. -/
theorem betweenBy_added (before after : List D) (k : K) :
    (betweenBy key before after).added.filter (fun x => key x == k) =
      (after.filter (fun x => key x == k)).drop ((before.map key).count k) :=
  excessBy_filter _ _ _ _

theorem betweenBy_removed (before after : List D) (k : K) :
    (betweenBy key before after).removed.filter (fun x => key x == k) =
      (before.filter (fun x => key x == k)).drop ((after.map key).count k) :=
  excessBy_filter _ _ _ _

theorem betweenBy_added_nil (before after : List D) :
    (betweenBy key before after).added = [] ↔
      ∀ k, (after.map key).count k ≤ (before.map key).count k := by
  rw [← added_nil,← betweenBy_map key before after]
  simp

theorem betweenBy_removed_nil (before after : List D) :
    (betweenBy key before after).removed = [] ↔
      ∀ k, (before.map key).count k ≤ (after.map key).count k :=
  betweenBy_added_nil key after before

/-- Return additions in destination order without computing removals. -/
def addedBy (before after : List D) := excessBy key after before

theorem addedBy_eq (before after : List D) :
    addedBy key before after = (betweenBy key before after).added := rfl

theorem betweenBy_id [DecidableEq D] (before after : List D) :
    betweenBy id before after = between before after := by
  simpa using betweenBy_map id before after

end Gamelib.IssueDelta
namespace Gamelib.IssueDelta
variable {D K : Type} [DecidableEq K] (key : D → K)

private theorem excessBy_cons (x : D) (xs ys : List D) :
    excessBy key (x :: xs) ys =
      if key x ∈ ys.map key then
        excessBy key xs (ys.eraseP (fun y => key x == key y))
      else x :: excessBy key xs ys := by
  induction ys generalizing xs with
  | nil => simp [excessBy]
  | cons y ys ih =>
    by_cases eq : key x = key y
    · simp [excessBy,eq]
    · have ne := Ne.symm eq
      simp only [List.map_cons,List.mem_cons,eq,false_or,List.eraseP_cons,
        beq_iff_eq,↓reduceIte]
      unfold excessBy at ih ⊢
      simp only [List.foldl_cons,List.eraseP_cons,beq_iff_eq,ne,↓reduceIte,ih]

variable [Hashable K]

private def scan (table : Std.HashMap K Nat) (acc : List D) : List D → List D
  | [] => acc.reverse
  | x :: xs =>
    let k := key x
    let n := table[k]?.getD 0
    if 0 < n then scan (table.insert k (n-1)) acc xs
    else scan table (x::acc) xs

private theorem scan_eq (table : Std.HashMap K Nat) (acc xs ys : List D)
    (counts : ∀ k, table[k]?.getD 0 = (ys.map key).count k) :
    scan key table acc xs = acc.reverse ++ excessBy key xs ys := by
  induction xs generalizing table acc ys with
  | nil =>
    have empty := excessBy_sublist key [] ys
    simp at empty
    simp [scan,empty]
  | cons x xs ih =>
    rw [scan,excessBy_cons]
    simp only [counts,List.count_pos_iff]
    split
    · apply ih
      intro k
      have erase : (ys.eraseP (fun y => key x == key y)).map key = (ys.map key).erase (key x) := by
        rw [List.erase_eq_eraseP,List.eraseP_map]
        rfl
      rw [erase,List.count_erase,Std.HashMap.getElem?_insert]
      by_cases h : key x = k <;> simp [h,counts]
    · rw [ih table (x::acc) ys counts]
      simp

private def indexedExcess (xs ys : List D) := scan key (countByKey key ys) [] xs

private theorem indexedExcess_eq (xs ys : List D) :
    indexedExcess key xs ys = excessBy key xs ys := by
  simpa [indexedExcess] using scan_eq key _ [] xs ys (countByKey_lookup key ys)

/-- Count occurrences in a hash table, then scan each snapshot in order.
Only the key needs equality and hashing. Use `id` to compare full records. -/
def indexedBy (before after : List D) : IssueDelta D :=
  ⟨indexedExcess key after before,indexedExcess key before after⟩

/-- The index preserves every original record and its order, including
unmatched duplicates and keys that share a hash. -/
theorem indexedBy_eq (before after : List D) :
    indexedBy key before after = betweenBy key before after := by
  simp [indexedBy,betweenBy,indexedExcess_eq]

/-- Index only the source snapshot and retain unmatched destination records in order. -/
def indexedAddedBy (before after : List D) := indexedExcess key after before

theorem indexedAddedBy_eq (before after : List D) :
    indexedAddedBy key before after = addedBy key before after :=
  indexedExcess_eq key after before

end Gamelib.IssueDelta
