import Gamelib.Core.Threshold.Witness
import Gamelib.Time.Routing.Pool
import Gamelib.Time.Routing.Search.Basic

/-! Minimize the number of channels while keeping each key on a single channel. -/

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

section
variable {K : Type} [DecidableEq K] (key : Booking I T → K)

omit [DecidableEq C] [DecidableEq K] in
private theorem stableNecessary {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : StableRouting allowed key items pairs) :
    items.Pairwise (fun a b => key a = key b → Compatible a b) := by
  obtain ⟨⟨order,_,compat⟩,stable⟩ := h
  rw [← order,List.pairwise_map]
  exact (compat.and stable).imp fun h eq => h.1 (h.2 eq)

/-- A stable assignment exists with one channel per distinct key exactly when
no two occurrences of the same key overlap. -/
theorem stableDistinct_iff (items : List (Booking I T)) :
    (∃ pairs, StableRouting (fun _ => List.range (items.map key).eraseDups.length)
      key items pairs) ↔ items.Pairwise (fun a b => key a = key b → Compatible a b) := by
  constructor
  · exact fun ⟨_,h⟩ => stableNecessary _ key h
  · intro ok
    let keys := (items.map key).eraseDups
    let slot := fun b => keys.idxOf (key b)
    have bound (b) (m : b ∈ items) : slot b < keys.length :=
      List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem m))
    refine ⟨items.map (fun b => (b,slot b)),⟨?_,?_,?_⟩,?_⟩
    · simp [Function.comp_def]
    · intro p m
      obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mpr (bound b h)
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ ok
      intro a b ma mb h eq
      apply h
      have same : slot a = slot b := eq
      have ha : keys[slot a]'(bound a ma) = key a := List.getElem_idxOf (bound a ma)
      have hb : keys[slot b]'(bound b mb) = key b := List.getElem_idxOf (bound b mb)
      rw [← ha,← hb]
      simp [same]
    · rw [List.pairwise_map]
      exact ok.imp fun {a b} _ (eq : key a = key b) => congrArg (fun k => keys.idxOf k) eq

private def stableSearch (items : List (Booking I T)) (limit : Nat) :=
  Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit

private theorem stableSearch_spec (items : List (Booking I T)) (limit : Nat) :
    let valid := fun n => StableRouting (fun _ => List.range n) key items
    match stableSearch key items limit with
    | none => ∀ n, n ≤ limit → ¬∃ pairs, valid n pairs
    | some (n,pairs) => valid n pairs ∧ n ≤ limit ∧ ∀ m, (∃ ps, valid m ps) → n ≤ m := by
  have spec := Threshold.findWith_valid (fun n => routeStable (fun _ => List.range n) key items) limit
    (fun n => StableRouting (fun _ => List.range n) key items) (by
      intro n
      cases h : routeStable (fun _ => List.range n) key items with
      | none => exact not_exists.mp ((routeStable_none_iff ..).mp h)
      | some pairs => exact routeStable_valid _ _ h)
    (by
      rintro a b pairs ⟨⟨order,ok,compat⟩,same⟩ le
      exact ⟨⟨order,fun p m =>
        List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp (ok p m)) le),compat⟩,same⟩)
  simp only [stableSearch]
  cases h : Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit <;>
    rw [h] at spec <;> exact spec

private theorem search_hit (items : List (Booking I T)) (limit n : Nat)
    (pairs : List (Booking I T × Nat)) (h : stableSearch key items limit = some (n,pairs)) :
    routeStable (fun _ => List.range n) key items = some pairs := by
  have spec := Threshold.findWith_boundary
    (fun m => routeStable (fun _ => List.range m) key items) limit
  unfold stableSearch at h
  rw [h] at spec
  exact spec.1

private def peakSearch (items : List (Booking I T)) (limit : Nat) :=
  let low := routingPeak items
  let run := fun n => routeStable (fun _ => List.range n) key items
  if low > limit then none
  else match run low with
    | some pairs => some (low,pairs)
    | none => Threshold.findWith? (fun n => if n ≤ low then none else run n) limit

private theorem peakSearch_eq (items : List (Booking I T)) (limit : Nat) :
    peakSearch key items limit = stableSearch key items limit := by
  let low := routingPeak items
  let run := fun n => routeStable (fun _ => List.range n) key items
  have spec := stableSearch_spec key items limit
  simp only [peakSearch]
  split
  · rename_i over
    cases h : stableSearch key items limit with
    | none => rfl
    | some pair =>
      obtain ⟨n,ps⟩ := pair
      rw [h] at spec
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (routingPeak_le spec.1.1) spec.2.1) over)
  · rename_i within
    cases hit : routeStable (fun _ => List.range (routingPeak items)) key items with
    | none =>
      have eq : (fun n => if n ≤ low then none else run n) = run := by
        funext n
        split
        · rename_i le
          by_cases same : n = low
          · subst n; exact hit.symm
          apply Eq.symm
          apply (routeStable_none_iff ..).mpr
          rintro ⟨ps,valid⟩
          exact same (Nat.le_antisymm le (routingPeak_le valid.1))
        · rfl
      exact congrArg (fun f => Threshold.findWith? f limit) eq
    | some pairs =>
      have valid := routeStable_valid _ _ hit
      cases h : stableSearch key items limit with
      | none =>
        rw [h] at spec
        exact False.elim (spec _ (Nat.le_of_not_gt within) ⟨pairs,valid⟩)
      | some pair =>
        obtain ⟨n,ps⟩ := pair
        rw [h] at spec
        have eq := Nat.le_antisymm (spec.2.2 _ ⟨pairs,valid⟩) (routingPeak_le spec.1.1)
        subst n
        have same := hit.symm.trans (search_hit key items _ _ _ h)
        rw [Option.some.inj same]

/-- Find the smallest pool of interchangeable channels up to the inclusive limit.
Channels are numbered from zero. Reject same-key overlaps before building choices. -/
def minimumStable (items : List (Booking I T)) (limit : Nat) :=
  if items.Pairwise (fun a b => key a = key b → a.slot.overlap b.slot = false) then
    peakSearch key items (min limit (items.map key).eraseDups.length)
  else none

/-- Capping the search preserves the full assignment, including its order. -/
theorem minimumStable_eq (items : List (Booking I T)) (limit : Nat) :
    minimumStable key items limit =
      Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit := by
  let count := (items.map key).eraseDups.length
  change minimumStable key items limit = stableSearch key items limit
  have full := stableSearch_spec key items limit
  unfold minimumStable
  split
  · rename_i ok
    rw [peakSearch_eq]
    have enough := (stableDistinct_iff key items).mpr ok
    have small := stableSearch_spec key items (min limit count)
    cases a : stableSearch key items (min limit count) with
    | none =>
      rw [a] at small
      cases b : stableSearch key items limit with
      | none => rfl
      | some pair =>
        obtain ⟨n,ps⟩ := pair
        rw [b] at full
        exact False.elim (small n (Nat.le_min.mpr ⟨full.2.1,full.2.2 count enough⟩) ⟨ps,full.1⟩)
    | some pair =>
      obtain ⟨n,ps⟩ := pair
      rw [a] at small
      cases b : stableSearch key items limit with
      | none =>
        rw [b] at full
        exact False.elim (full n (Nat.le_trans small.2.1 (Nat.min_le_left ..)) ⟨ps,small.1⟩)
      | some pair =>
        obtain ⟨m,qs⟩ := pair
        rw [b] at full
        have eq := Nat.le_antisymm (small.2.2 m ⟨qs,full.1⟩) (full.2.2 n ⟨ps,small.1⟩)
        subst m
        have same := (search_hit key items _ _ _ a).symm.trans (search_hit key items _ _ _ b)
        rw [Option.some.inj same]
  · rename_i bad
    cases b : stableSearch key items limit with
    | none => rfl
    | some pair =>
      obtain ⟨n,ps⟩ := pair
      rw [b] at full
      exact False.elim (bad (stableNecessary _ key full.1))

theorem minimumStable_spec (items : List (Booking I T)) (limit : Nat) :
    let valid := fun n => StableRouting (fun _ => List.range n) key items
    match minimumStable key items limit with
    | none => ∀ n, n ≤ limit → ¬∃ pairs, valid n pairs
    | some (n,pairs) => valid n pairs ∧ n ≤ limit ∧ ∀ m, (∃ ps, valid m ps) → n ≤ m := by
  rw [minimumStable_eq]
  have spec := stableSearch_spec key items limit
  unfold stableSearch at spec
  cases h : Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit <;>
    rw [h] at spec <;> exact spec

end

end Gamelib.Booking
