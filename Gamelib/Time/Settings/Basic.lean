import Gamelib.Time.Spacetime.Order

/-! Read a setting from timestamped assignments and replay sampled values. -/

namespace Gamelib.Timed

variable {S : Type}

/-- Read the latest assignment through this tick. The last input wins ties. -/
def valueAt (initial : S) (changes : Timeline Nat S) (t : Nat) : S :=
  let sorted := changes.mergeSort noLater
  (((sorted.filter (·.atTime ≤ t)).getLast?).map (·.event)).getD initial

theorem valueAt_stable (initial : S) (changes : Timeline Nat S) {t u : Nat}
    (same : ∀ c ∈ changes, c.atTime ≤ t ↔ c.atTime ≤ u) :
    valueAt initial changes t = valueAt initial changes u := by
  unfold valueAt
  have eq : (changes.mergeSort noLater).filter (·.atTime ≤ t) =
      (changes.mergeSort noLater).filter (·.atTime ≤ u) := by
    rw [filter_sort,filter_sort]
    congr 1
    apply List.filter_congr
    intro c m
    simp [same c m]
  simp only [eq]

theorem valueAt_assignment (initial : S) (changes : Timeline Nat S) (t : Nat)
    {x : Timed Nat S} (last : (changes.filter (·.atTime == t)).getLast? = some x) :
    valueAt initial changes t = x.event := by
  rw [← sort_at_tick] at last
  simp only [valueAt]
  cases t with
  | zero =>
    have eq : (fun p : Timed Nat S => decide (p.atTime ≤ 0)) = (fun p => p.atTime == 0) := by
      funext p
      apply Bool.eq_iff_iff.mpr; simp
    rw [eq,last]; rfl
  | succ t =>
    have split := sort_split t changes
    rw [← filter_sort,← filter_sort] at split
    rw [split,List.filter_append,List.filter_filter,List.filter_filter] at last ⊢
    have a : (fun p : Timed Nat S => (p.atTime == t+1) && decide (p.atTime ≤ t)) =
        fun _ => false := by funext p; simp; omega
    have b : (fun p : Timed Nat S => decide (p.atTime ≤ t+1) && decide (t < p.atTime)) =
        fun p => (p.atTime == t+1) && decide (t < p.atTime) := by
      funext p
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [a,List.filter_eq_nil_iff.mpr (by simp),List.nil_append] at last
    rw [b,List.getLast?_append,last]
    rfl

theorem valueAt_zero_of_not_mem (initial : S) (xs : Timeline Nat S)
    (miss : 0 ∉ xs.map Timed.atTime) : valueAt initial xs 0 = initial := by
  have empty : (xs.mergeSort noLater).filter (·.atTime ≤ 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m le
    have zero : x.atTime = 0 := by simpa using le
    exact miss (List.mem_map.mpr ⟨x,List.mem_mergeSort.mp m,zero⟩)
  simp only [valueAt,empty]
  rfl

theorem valueAt_succ_of_not_mem (initial : S) (xs : Timeline Nat S) (t : Nat)
    (miss : t+1 ∉ xs.map Timed.atTime) :
    valueAt initial xs (t+1) = valueAt initial xs t := by
  apply valueAt_stable
  intro x hx
  have ne : x.atTime ≠ t+1 := fun eq => miss (List.mem_map.mpr ⟨x,hx,eq⟩)
  omega

/-- Replay samples at any set of ticks covering all changes, including an
initial assignment at zero when the initial value differs from the sample. -/
theorem replaySamples (initial : S) (ticks : List Nat) (sample : Nat → S)
    (start : 0 ∉ ticks → initial = sample 0)
    (stable : ∀ t, t+1 ∉ ticks → sample t = sample (t+1)) (t : Nat) :
    valueAt initial (ticks.map fun k => Timed.mk k (sample k)) t = sample t := by
  let xs := ticks.map fun k => Timed.mk k (sample k)
  have times : xs.map Timed.atTime = ticks := by simp [xs,Function.comp_def]
  have hit (k : Nat) (m : k ∈ ticks) : valueAt initial xs k = sample k := by
    let hits := xs.filter (·.atTime == k)
    have nonempty : hits ≠ [] := by
      have h : Timed.mk k (sample k) ∈ hits :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem m,by simp⟩
      exact List.ne_nil_of_mem h
    have last := List.getLast?_eq_some_getLast nonempty
    obtain ⟨mem,eq⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
    rw [valueAt_assignment _ _ _ last]
    have event (x) (hx : x ∈ xs) : x.event = sample x.atTime := by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      rfl
    rw [event _ mem,beq_iff_eq.mp eq]
  change valueAt initial xs t = sample t
  induction t with
  | zero =>
    by_cases m : 0 ∈ ticks
    · exact hit _ m
    rw [valueAt_zero_of_not_mem _ _ (by rwa [times]),start m]
  | succ t ih =>
    by_cases m : t+1 ∈ ticks
    · exact hit _ m
    rw [valueAt_succ_of_not_mem _ _ _ (by rwa [times]),ih,stable t m]

private def updateLatest (t : Nat) (best : Option (Timed Nat S)) (x : Timed Nat S) :=
  if x.atTime ≤ t then
    match best with
    | none => some x
    | some y => if y.atTime ≤ x.atTime then some x else best
  else best

/-- The latest assignment through tick `t`, including its original timestamp.
The last input wins ties. A write of the initial value still counts as a write. -/
def latest? (changes : Timeline Nat S) (t : Nat) : Option (Timed Nat S) :=
  changes.foldl (updateLatest t) none

theorem latest_spec (changes : Timeline Nat S) (t : Nat) :
    match latest? changes t with
    | none => ∀ x ∈ changes, t < x.atTime
    | some y => y.atTime ≤ t ∧
        (changes.filter (·.atTime == y.atTime)).getLast? = some y ∧
        ∀ x ∈ changes, x.atTime ≤ t → x.atTime ≤ y.atTime := by
  rw [← List.reverse_reverse changes]
  generalize changes.reverse = xs
  induction xs with
  | nil => simp [latest?]
  | cons x xs ih =>
    rw [List.reverse_cons,latest?,List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold latest? at ih
    cases h : xs.reverse.foldl (updateLatest t) none with
    | none =>
      rw [h] at ih
      change ∀ y ∈ xs.reverse, t < y.atTime at ih
      by_cases due : x.atTime ≤ t
      · simp [updateLatest,due,List.filter_append]
        simp only [List.mem_reverse] at ih
        grind
      · simp [updateLatest,due]
        simp only [List.mem_reverse] at ih
        grind
    | some y =>
      rw [h] at ih
      obtain ⟨valid,last,maximal⟩ := ih
      by_cases later : x.atTime ≤ t ∧ y.atTime ≤ x.atTime
      · simp [updateLatest,later.1,later.2,List.filter_append]
        intro z mem le
        rcases mem with mem | rfl
        · exact Nat.le_trans (maximal z (List.mem_reverse.mpr mem) le) later.2
        · exact Nat.le_refl _
      · have ne : x.atTime ≠ y.atTime := by omega
        have keep : updateLatest t (some y) x = some y := by
          unfold updateLatest
          by_cases due : x.atTime ≤ t
          · simp [due,show ¬ y.atTime ≤ x.atTime by omega]
          · simp [due]
        rw [keep]
        refine ⟨valid,?_,?_⟩
        · simpa [List.filter_append,ne] using last
        · intro z m le
          rcases List.mem_append.mp m with seen | singleton
          · exact maximal z seen le
          · obtain rfl := List.mem_singleton.mp singleton
            omega

theorem latest_eq_none (changes : Timeline Nat S) (t : Nat) :
    latest? changes t = none ↔ ∀ x ∈ changes, t < x.atTime := by
  have spec := latest_spec changes t
  cases h : latest? changes t with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some y =>
    rw [h] at spec
    obtain ⟨due,last,_⟩ := spec
    have mem := (List.mem_filter.mp (List.mem_of_getLast? last)).1
    exact iff_of_false (by simp) fun all => Nat.not_lt.mpr due (all y mem)

/-- The chosen write has the greatest eligible timestamp and comes last
among the input assignments at that timestamp. -/
theorem latest_eq_some_iff (changes : Timeline Nat S) (t : Nat) (x : Timed Nat S) :
    latest? changes t = some x ↔ x.atTime ≤ t ∧
      (changes.filter (·.atTime == x.atTime)).getLast? = some x ∧
      ∀ y ∈ changes, y.atTime ≤ t → y.atTime ≤ x.atTime := by
  have spec := latest_spec changes t
  constructor
  · intro found
    rw [found] at spec
    exact spec
  · rintro ⟨due,last,maximal⟩
    have mem := (List.mem_filter.mp (List.mem_of_getLast? last)).1
    cases h : latest? changes t with
    | none => exact False.elim (Nat.not_lt.mpr due ((latest_eq_none changes t).mp h x mem))
    | some y =>
      rw [h] at spec
      obtain ⟨valid,hit,bound⟩ := spec
      have seen := (List.mem_filter.mp (List.mem_of_getLast? hit)).1
      have same := Nat.le_antisymm (maximal y seen valid) (bound x mem due)
      rw [same] at hit
      exact hit.symm.trans last

theorem valueAt_eq_latest (initial : S) (changes : Timeline Nat S) (t : Nat) :
    valueAt initial changes t = ((latest? changes t).map Timed.event).getD initial := by
  have spec := latest_spec changes t
  cases h : latest? changes t with
  | none =>
    rw [h] at spec
    have miss : 0 ∉ changes.map Timed.atTime := by
      rintro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      have := spec x hx
      omega
    rw [valueAt_stable initial changes (u := 0) (fun x hx => by have := spec x hx; omega)]
    exact valueAt_zero_of_not_mem initial changes miss
  | some y =>
    rw [h] at spec
    obtain ⟨due,last,maximal⟩ := spec
    rw [valueAt_stable initial changes (u := y.atTime)
      (fun x hx => ⟨maximal x hx,fun le => Nat.le_trans le due⟩)]
    exact valueAt_assignment initial changes _ last

private def readLatest (initial : S) (changes : Timeline Nat S) (t : Nat) :=
  ((latest? changes t).map Timed.event).getD initial

@[csimp] private theorem valueAt_fast : @valueAt = @readLatest := by
  funext S initial changes t
  exact valueAt_eq_latest initial changes t

end Gamelib.Timed
