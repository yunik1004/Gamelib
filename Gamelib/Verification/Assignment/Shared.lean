import Gamelib.Verification.Assignment.Optimization

namespace Gamelib.Assignment

variable {A : Type}

section SharedCosts
variable {K : Type} [DecidableEq K] (uses : A → List K)

/-- Resources used by the selection, in order of first use. -/
def sharedKeys (xs : List A) := (xs.flatMap uses).eraseDups

theorem mem_sharedKeys (k : K) (xs : List A) :
    k ∈ sharedKeys uses xs ↔ ∃ x ∈ xs, k ∈ uses x := by
  simp [sharedKeys,List.mem_flatMap]

private def commonKeys : List A → List K
  | [] => []
  | x::xs => (uses x).filter fun k => xs.all fun y => (uses y).contains k

private theorem commonKeys_subset {row : List A} {a : A} (mem : a ∈ row) :
    commonKeys uses row ⊆ uses a := by
  cases row with
  | nil => contradiction
  | cons x xs =>
    intro k hk
    simp [commonKeys] at hk
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hk.1
    · exact hk.2 a tail

/-- Keys required by every candidate in at least one nonempty row. -/
def forcedKeys (rows : List (List A)) := (rows.flatMap (commonKeys uses)).eraseDups

theorem forcedKeys_subset {rows : List (List A)} {xs : List A} (picks : Picks rows xs) :
    forcedKeys uses rows ⊆ sharedKeys uses xs := by
  intro k hk
  rw [mem_sharedKeys]
  simp only [forcedKeys,List.mem_eraseDups,List.mem_flatMap] at hk
  induction rows generalizing xs with
  | nil => simp at hk
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨r,mem,key⟩ := hk
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨x,by simp,commonKeys_subset uses picks.1 key⟩
      · obtain ⟨a,ha,usesKey⟩ := ih picks.2 ⟨r,tail,key⟩
        exact ⟨a,List.mem_cons_of_mem _ ha,usesKey⟩

/-- For nonempty rows the test finds every key required by independent
choices. Pairwise compatibility and quotas can force additional keys. -/
theorem mem_forcedKeys_iff (k : K) (rows : List (List A))
    (nonempty : ∀ row ∈ rows, row ≠ []) :
    k ∈ forcedKeys uses rows ↔ ∀ xs, Picks rows xs → k ∈ sharedKeys uses xs := by
  refine ⟨fun hk _ picks => forcedKeys_subset uses picks hk,?_⟩
  suffices ∀ rs : List (List A), (∀ row ∈ rs, row ≠ []) →
      k ∉ forcedKeys uses rs → ∃ xs, Picks rs xs ∧ k ∉ sharedKeys uses xs by
    intro all
    by_cases forced : k ∈ forcedKeys uses rows
    · exact forced
    obtain ⟨xs,picks,miss⟩ := this rows nonempty forced
    exact (miss (all xs picks)).elim
  intro rs
  induction rs with
  | nil => exact fun _ _ => ⟨[],by simp [Picks,sharedKeys]⟩
  | cons row rs ih =>
    intro present absent
    have absent' : k ∉ commonKeys uses row ∧ k ∉ forcedKeys uses rs := by
      simpa [forcedKeys] using absent
    obtain ⟨xs,picks,miss⟩ := ih (fun r h => present r (by simp [h])) absent'.2
    have choice : ∃ x ∈ row, k ∉ uses x := by
      cases row with
      | nil => exact (present [] (by simp) rfl).elim
      | cons x row =>
        by_cases hit : k ∈ uses x
        · have no := absent'.1
          simp [commonKeys,hit] at no
          obtain ⟨y,mem,notUsed⟩ := no
          exact ⟨y,by simp [mem],notUsed⟩
        · exact ⟨x,by simp,hit⟩
    obtain ⟨x,mem,unused⟩ := choice
    exact ⟨x::xs,⟨mem,picks⟩,by simpa [sharedKeys,unused] using miss⟩

private theorem sum_subset (price : K → Nat) {xs ys : List K} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : (xs.map price).sum ≤ (ys.map price).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have perm := List.perm_cons_erase (sub (List.mem_cons_self ..))
    rw [(perm.map price).sum_nat,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add_left
    apply ih rest
    intro key mem
    have ne : key ≠ k := by rintro rfl; contradiction
    exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ mem))

/-- Charge each resource once across all selected items. A resource forced
by several unfilled rows contributes only once to the lower bound. -/
def Objective.shared (price : K → Nat) : Objective A where
  score xs := ((sharedKeys uses xs).map price).sum
  bound rev rows :=
    (((rev.flatMap uses) ++ forcedKeys uses rows).eraseDups.map price).sum
  lower := by
    intro rev rows xs picks
    apply sum_subset price (eraseDups_nodup _)
    intro key mem
    simp only [List.mem_eraseDups,List.mem_append] at mem
    rw [mem_sharedKeys]
    rcases mem with seen | forced
    · obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp seen
      exact ⟨x,by simp [hx],hk⟩
    · obtain ⟨x,hx,hk⟩ := (mem_sharedKeys uses _ _).mp (forcedKeys_subset uses picks forced)
      exact ⟨x,by simp [hx],hk⟩

end SharedCosts

end Gamelib.Assignment
