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

private theorem required_subset (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    (rev.flatMap uses ++ forcedKeys uses rows).eraseDups ⊆ sharedKeys uses (rev.reverse ++ xs) := by
  intro key mem
  simp only [List.mem_eraseDups,List.mem_append] at mem
  rw [mem_sharedKeys]
  rcases mem with seen | forced
  · obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp seen
    exact ⟨x,by simp [hx],hk⟩
  · obtain ⟨x,hx,hk⟩ := (mem_sharedKeys uses _ _).mp (forcedKeys_subset uses picks forced)
    exact ⟨x,by simp [hx],hk⟩

/-- Charge each resource once across all selected items. A resource forced
by several unfilled rows contributes only once to the lower bound. -/
def Objective.shared (price : K → Nat) : Objective A where
  score xs := ((sharedKeys uses xs).map price).sum
  bound rev rows :=
    (((rev.flatMap uses) ++ forcedKeys uses rows).eraseDups.map price).sum
  lower := by
    intro rev rows xs picks
    apply sum_subset price (eraseDups_nodup _)
    exact required_subset uses rev picks

private theorem picks_subset {rows : List (List A)} {xs : List A} (picks : Picks rows xs) :
    xs ⊆ rows.flatten := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      intro y m
      rw [List.flatten_cons,List.mem_append]
      rcases List.mem_cons.mp m with rfl | tail
      · exact .inl picks.1
      · exact .inr (ih picks.2 tail)

private def fresh (required : List K) (x : A) :=
  ((uses x).filter (fun k => !required.contains k)).eraseDups

private def capacity (required : List K) (row : List A) :=
  (0 :: row.map (fun x => (fresh uses required x).length)).max (by simp)

private theorem capacity_bound (required : List K) {rows : List (List A)}
    {xs : List A} (picks : Picks rows xs) :
    (xs.flatMap (fresh uses required)).length ≤ (rows.map (capacity uses required)).sum := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      refine Nat.add_le_add ?_ (ih picks.2)
      unfold capacity
      have mem : (fresh uses required x).length ∈ 0 :: row.map (fun y => (fresh uses required y).length) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,picks.1,rfl⟩)
      exact List.le_max_of_mem mem

private theorem distinct_bound (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    let required := (rev.flatMap uses ++ forcedKeys uses rows).eraseDups
    (sharedKeys uses (rev.reverse ++ xs)).length ≤
      required.length + (rows.map (capacity uses required)).sum := by
  intro required
  have sub : sharedKeys uses (rev.reverse ++ xs) ⊆ required ++ xs.flatMap (fresh uses required) := by
    intro k m
    rw [List.mem_append]
    by_cases seen : k ∈ required
    · exact .inl seen
    obtain ⟨x,hx,hk⟩ := (mem_sharedKeys uses _ _).mp m
    simp only [List.mem_append,List.mem_reverse] at hx
    rcases hx with chosen | remaining
    · exact .inl (List.mem_eraseDups.mpr (List.mem_append.mpr
        (.inl (List.mem_flatMap.mpr ⟨x,chosen,hk⟩))))
    · exact .inr (List.mem_flatMap.mpr ⟨x,remaining,by simp [fresh,hk,seen]⟩)
  have le := (eraseDups_nodup _).length_le_of_subset sub
  rw [List.length_append] at le
  exact Nat.le_trans le (Nat.add_le_add_left (capacity_bound uses required picks) _)

/-- Constrain the number of distinct keys across all choices. A partial selection
must fit the cap with all forced keys and reach the minimum with all available keys. -/
def Limit.distinct (count : Interval Nat) : Limit A where
  maximum := 0
  measure := {
    score := fun xs => if count.contains (sharedKeys uses xs).length then 0 else 1
    bound := fun rev rows =>
      let required := (rev.flatMap uses ++ forcedKeys uses rows).eraseDups
      if required.length ≤ count.last &&
          (count.first ≤ required.length ||
            (count.first ≤ required.length + (rows.map (capacity uses required)).sum &&
             count.first ≤ (sharedKeys uses (rev ++ rows.flatten)).length)) then 0 else 1
    lower := by
      intro rev rows xs picks
      dsimp only
      split
      · exact Nat.zero_le _
      rename_i impossible
      split
      · rename_i ok
        exfalso
        apply impossible
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
        constructor
        · refine Nat.le_trans ((eraseDups_nodup _).length_le_of_subset ?_) ok.2
          exact required_subset uses rev picks
        · refine .inr ⟨Nat.le_trans ok.1 (distinct_bound uses rev picks),?_⟩
          refine Nat.le_trans ok.1 ((eraseDups_nodup _).length_le_of_subset ?_)
          intro k mem
          obtain ⟨x,hx,hk⟩ := (mem_sharedKeys uses _ _).mp mem
          rw [mem_sharedKeys]
          refine ⟨x,?_,hk⟩
          simp only [List.mem_append,List.mem_reverse] at hx ⊢
          exact hx.imp_right (fun h => picks_subset picks h)
      · exact Nat.le_refl _ }

theorem Limit.distinct_iff (count : Interval Nat) (xs : List A) :
    (Limit.distinct uses count).measure.score xs ≤ (Limit.distinct uses count).maximum ↔
      count.contains (sharedKeys uses xs).length := by
  simp [Limit.distinct]

end SharedCosts

end Gamelib.Assignment
