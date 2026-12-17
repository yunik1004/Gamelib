import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Exchange.Basic

namespace Gamelib

inductive LedgerIssue (K : Type) where
  | unfunded (index : Nat)
  | count (kind : K) (expected actual : Nat)
  deriving Repr, DecidableEq

namespace Exchange
variable {K : Type} [DecidableEq K]

def inventory (items : List K) : Stock K := fun k => items.count k

/-- Compare the declared stock changes with all observed item counts.
The first unpaid exchange has a zero-based index. -/
def discrepancy? (before after : List K) (es : List (Exchange K)) : Option (LedgerIssue K) :=
  match runChecked (inventory before) es with
  | .error index => some (.unfunded index)
  | .ok stock =>
    ((before ++ after ++ kinds es).eraseDups.find? fun k => stock k != after.count k).map
      fun k => .count k (stock k) (after.count k)

private theorem find_eraseDups (xs : List K) (p : K → Bool) :
    xs.eraseDups.find? p = xs.find? p := by
  suffices ∀ seen : List K, (List.eraseDupsBy.loop (· == ·) xs seen).find? p =
      (seen.reverse ++ xs).find? p from this []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro seen
    rw [List.eraseDupsBy.loop]
    cases hx : seen.any (x == ·) with
    | false => simp [ih]
    | true =>
      rw [ih,List.find?_append,List.find?_append]
      cases found : seen.reverse.find? p with
      | some => rfl
      | none =>
        have known : x ∈ seen.reverse := by simpa using hx
        have skip := List.find?_eq_none.mp found x known
        simp [skip]

/-- Inspect the opening items, closing items, then the costs and outputs of
each exchange in order. A repeated kind cannot change the first mismatch. -/
theorem discrepancy_eq_find (before after : List K) (es : List (Exchange K)) :
    discrepancy? before after es = match runChecked (inventory before) es with
    | .error index => some (.unfunded index)
    | .ok stock =>
      ((before ++ after ++ es.flatMap (fun e => (e.costs ++ e.outputs).map Prod.fst)).find?
        fun k => stock k != after.count k).map fun k => .count k (stock k) (after.count k) := by
  rw [discrepancy?]
  split
  · rfl
  · simp only [kinds,find_eraseDups,List.find?_append]

-- Compare each kind once and reuse both counts in the first mismatch.
private def findFresh (expected actual : Stock K) (seen : List K) : List K → Option (LedgerIssue K)
  | [] => none
  | k :: rest =>
    if k ∈ seen then findFresh expected actual seen rest
    else
      let n := expected k
      let m := actual k
      if n != m then some (.count k n m)
      else findFresh expected actual (k :: seen) rest

private theorem findFresh_eq (expected actual : Stock K) (seen keys : List K)
    (agree : ∀ k ∈ seen, expected k = actual k) :
    findFresh expected actual seen keys =
      (keys.find? fun k => expected k != actual k).map fun k => .count k (expected k) (actual k) := by
  induction keys generalizing seen with
  | nil => rfl
  | cons k rest ih =>
    by_cases known : k ∈ seen
    · simp [findFresh,known,agree k known,ih seen agree]
    · by_cases h : expected k = actual k
      · have next : ∀ j ∈ k :: seen, expected j = actual j := List.forall_mem_cons.mpr ⟨h,agree⟩
        simp [findFresh,known,h,ih _ next]
      · simp [findFresh,known,h]

private def discrepancyScan (before after : List K) (es : List (Exchange K)) : Option (LedgerIssue K) :=
  match runChecked (inventory before) es with
  | .error index => some (.unfunded index)
  | .ok stock =>
    findFresh stock (inventory after) []
      (before ++ after ++ es.flatMap (fun e => (e.costs ++ e.outputs).map Prod.fst))

@[csimp] private theorem discrepancy_scan_eq : @discrepancy? = @discrepancyScan := by
  funext K inst before after es
  rw [discrepancy_eq_find, discrepancyScan]
  split
  · rfl
  · exact (findFresh_eq _ (inventory after) [] _ (by simp)).symm

theorem discrepancy_none (before after : List K) (es : List (Exchange K)) :
    discrepancy? before after es = none ↔ run (inventory before) es = some (inventory after) := by
  rw [discrepancy?,← runChecked_toOption]
  cases result : runChecked (inventory before) es with
  | error => simp [Except.toOption]
  | ok stock =>
    have h : run (inventory before) es = some stock := by rw [← runChecked_toOption,result]; rfl
    simp only [Except.toOption,Option.map_eq_none_iff,List.find?_eq_none,List.mem_eraseDups,
      bne_iff_ne,Decidable.not_not,Option.some.injEq]
    constructor
    · intro agree
      funext k
      by_cases present : k ∈ before ++ after ++ kinds es
      · exact agree k present
      simp at present
      rw [unchanged h present.2.2]
      simp [inventory,List.count_eq_zero_of_not_mem present.1,List.count_eq_zero_of_not_mem present.2.1]
    · rintro rfl
      exact fun _ _ => rfl

theorem discrepancy_count {before after : List K} {es : List (Exchange K)} {k : K} {n m : Nat}
    (hit : discrepancy? before after es = some (.count k n m)) :
    ∃ stock, run (inventory before) es = some stock ∧ stock k = n ∧ after.count k = m ∧ n ≠ m := by
  rw [discrepancy?] at hit
  split at hit
  · cases hit
  · rename_i stock ok
    obtain ⟨item,found,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    have settled : run (inventory before) es = some stock := by rw [← runChecked_toOption,ok]; rfl
    exact ⟨stock,settled,rfl,rfl,by simpa using List.find?_some found⟩

theorem discrepancy_unfunded {before after : List K} {es : List (Exchange K)} {index : Nat}
    (hit : discrepancy? before after es = some (.unfunded index)) :
    index < es.length ∧ (run (inventory before) (es.take index)).isSome ∧
      run (inventory before) (es.take (index+1)) = none := by
  rw [discrepancy?] at hit
  split at hit
  · rename_i failed bad
    cases hit
    exact runChecked_error bad
  · obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad

/-- With no declared exchanges the lists must agree up to order, including multiplicities. -/
theorem discrepancy_nil_iff (before after : List K) :
    discrepancy? before after [] = none ↔ before.Perm after := by
  rw [discrepancy_none,run,Option.some.injEq,List.perm_iff_count]
  exact funext_iff

end Exchange
end Gamelib
