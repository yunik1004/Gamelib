import Gamelib.Time.Order.Distinct
import Gamelib.Time.Settings.Index

/-! Remove assignments that leave the effective setting unchanged. -/

namespace Gamelib.Timed

variable {S T : Type}

section
variable [DecidableEq S] (initial : S) (xs : Timeline Nat S)

private def changed (initial : S) (sample : Nat → S) (t : Nat) :=
  decide (sample t ≠ if t = 0 then initial else sample (t-1))

/-- Keep the last assignment at each tick only if it changes the effective value. -/
def compact : Timeline Nat S :=
  let index := prepare initial xs
  let sample := fun t => (index.lookup t).value
  ((TimeOrder.distinctTicks (xs.map Timed.atTime)).filter (changed initial sample)).map
    fun t => ⟨t,sample t⟩

private def changeTimes :=
  (TimeOrder.distinctTicks (xs.map Timed.atTime)).filter (changed initial (valueAt initial xs))

private theorem compact_eq :
    compact initial xs = (changeTimes initial xs).map (fun t => ⟨t,valueAt initial xs t⟩) := by
  simp only [compact,changeTimes,prepare_eq]

omit [DecidableEq S] in
private theorem change_requires (t : Nat)
    (h : valueAt initial xs t ≠ if t = 0 then initial else valueAt initial xs (t-1)) :
    t ∈ xs.map Timed.atTime := by
  apply Classical.byContradiction
  intro miss
  apply h
  cases t with
  | zero => exact valueAt_zero_of_not_mem initial xs miss
  | succ t => simpa using valueAt_succ_of_not_mem initial xs t miss

private theorem mem_changeTimes (t : Nat) :
    t ∈ changeTimes initial xs ↔
      valueAt initial xs t ≠ if t = 0 then initial else valueAt initial xs (t-1) := by
  simp only [changeTimes,TimeOrder.distinctTicks,List.mem_filter,TimeOrder.mem_sort,distinctFirst_eq,
    List.mem_eraseDups,changed,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨change_requires initial xs t h,h⟩⟩

theorem compact_times (t : Nat) :
    t ∈ (compact initial xs).map Timed.atTime ↔
      valueAt initial xs t ≠ if t = 0 then initial else valueAt initial xs (t-1) := by
  simpa [compact_eq,Function.comp_def] using mem_changeTimes initial xs t

private theorem changeTimes_ordered : (changeTimes initial xs).Pairwise (· < ·) :=
  (TimeOrder.distinctTicks_ordered _).filter _

theorem compact_ordered : ((compact initial xs).map Timed.atTime).Pairwise (· < ·) := by
  simpa [compact_eq,Function.comp_def] using changeTimes_ordered initial xs

theorem compact_replay (t : Nat) : valueAt initial (compact initial xs) t = valueAt initial xs t := by
  rw [compact_eq]
  apply replaySamples
  · intro miss
    simp [mem_changeTimes] at miss
    exact miss.symm
  · intro u miss
    simp [mem_changeTimes] at miss
    exact miss.symm

private theorem changeTimes_nodup : (changeTimes initial xs).Nodup :=
  (changeTimes_ordered initial xs).imp fun h => Nat.ne_of_lt h

/-- No timeline with the same initial value and replay can use fewer assignments. -/
theorem compact_minimal (ys : Timeline Nat S)
    (same : ∀ t, valueAt initial xs t = valueAt initial ys t) :
    (compact initial xs).length ≤ ys.length := by
  have sub : changeTimes initial xs ⊆ ys.map Timed.atTime := by
    intro t m
    rw [mem_changeTimes,same,same] at m
    exact change_requires initial ys t m
  rw [compact_eq,List.length_map]
  simpa using (changeTimes_nodup initial xs).length_le_of_subset sub

/-- Equality of compact timelines decides equality of replay at every tick. -/
theorem compact_eq_iff (ys : Timeline Nat S) :
    compact initial xs = compact initial ys ↔ ∀ t, valueAt initial xs t = valueAt initial ys t := by
  constructor
  · intro eq t
    rw [← compact_replay initial xs,eq,compact_replay]
  · intro same
    have eq : changeTimes initial xs = changeTimes initial ys := by
      apply List.Perm.eq_of_pairwise (le := (· < ·)) (by intros; omega)
        (changeTimes_ordered ..) (changeTimes_ordered ..)
      apply (List.perm_ext_iff_of_nodup (changeTimes_nodup ..) (changeTimes_nodup ..)).mpr
      intro t
      simp only [mem_changeTimes,same]
    simp only [compact_eq,eq,same]

theorem compact_idem : compact initial (compact initial xs) = compact initial xs :=
  (compact_eq_iff ..).mpr (compact_replay initial xs)

/-- An assignment survives exactly when it gives the effective value at its
tick and that value differs from the preceding value. -/
theorem mem_compact (x : Timed Nat S) :
    x ∈ compact initial xs ↔ x.event = valueAt initial xs x.atTime ∧
      x.event ≠ if x.atTime = 0 then initial else valueAt initial xs (x.atTime-1) := by
  rw [compact_eq,List.mem_map]
  constructor
  · rintro ⟨t,m,rfl⟩
    exact ⟨rfl,(mem_changeTimes ..).mp m⟩
  · rintro ⟨eq,ne⟩
    exact ⟨x.atTime,(mem_changeTimes ..).mpr (eq ▸ ne),by simp [← eq]⟩

omit [DecidableEq S] in
private theorem value_before (t : Nat) (future : ∀ y ∈ xs, t < y.atTime) :
    valueAt initial xs t = initial := by
  rw [valueAt_eq_latest,(latest_eq_none xs t).mpr future]
  rfl

omit [DecidableEq S] in
private theorem value_cons (x : Timed Nat S)
    (order : (x :: xs).Pairwise fun a b => a.atTime ≤ b.atTime) (t : Nat) :
    valueAt initial (x :: xs) t =
      if x.atTime ≤ t then valueAt x.event xs t else initial := by
  obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
  split
  · rename_i due
    have fixed (ys : Timeline Nat S) (ord : ys.Pairwise fun a b => a.atTime ≤ b.atTime) :
        ys.mergeSort noLater = ys := List.mergeSort_of_pairwise (ord.imp (by simp [noLater]))
    simp only [valueAt,fixed _ order,fixed _ rest,List.filter_cons,decide_eq_true due,
      ite_true,List.getLast?_cons]
    cases (xs.filter (·.atTime ≤ t)).getLast? <;> rfl
  · apply value_before
    exact List.forall_mem_cons.mpr ⟨by omega,fun y m => Nat.lt_of_lt_of_le (by omega) (before y m)⟩

private theorem compact_strict :
    (compact initial xs).Pairwise fun a b => a.atTime < b.atTime :=
  List.pairwise_map.mp (compact_ordered initial xs)

private theorem compact_head (x : Timed Nat S)
    (before : ∀ y ∈ xs, x.atTime < y.atTime)
    (rest : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    compact initial (x :: xs) =
      if x.event = initial then compact x.event xs else x :: compact x.event xs := by
  have order : (x :: xs).Pairwise (fun a b => a.atTime ≤ b.atTime) := List.pairwise_cons.mpr
    ⟨fun y m => Nat.le_of_lt (before y m),rest⟩
  have later (z : Timed Nat S) (m : z ∈ compact x.event xs) : x.atTime < z.atTime := by
    have hz := List.mem_map_of_mem (f := Timed.atTime) m
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp
      (change_requires x.event xs z.atTime ((compact_times ..).mp hz))
    exact eq ▸ before y mem
  have l := compact_strict initial (x :: xs)
  have r := compact_strict x.event xs
  have rr : (if x.event = initial then compact x.event xs else x :: compact x.event xs).Pairwise
      (fun a b => a.atTime < b.atTime) := by
    split
    · exact r
    · exact List.pairwise_cons.mpr ⟨later,r⟩
  apply List.Perm.eq_of_pairwise _ l rr
  · apply (List.perm_ext_iff_of_nodup (l.imp (fun h => by intro eq; subst_vars; omega))
      (rr.imp (fun h => by intro eq; subst_vars; omega))).mpr
    intro z
    rw [mem_compact,value_cons _ _ _ order,value_cons _ _ _ order]
    by_cases after : x.atTime < z.atTime
    · have ne : z ≠ x := by intro eq; subst z; omega
      have nz : z.atTime ≠ 0 := by omega
      have due : x.atTime ≤ z.atTime - 1 := by omega
      by_cases keep : x.event = initial <;> simp [keep,ne,mem_compact,nz,due,Nat.le_of_lt after]
    · have miss : z ∉ compact x.event xs := fun m => after (later z m)
      have early := value_before x.event xs z.atTime
        (fun y m => Nat.lt_of_le_of_lt (Nat.le_of_not_gt after) (before y m))
      rw [early]
      by_cases same : z.atTime = x.atTime
      · have eq : z = x ↔ z.event = x.event := by cases z; cases x; simp_all
        simp only [same,ite_true,Nat.le_refl]
        by_cases keep : x.event = initial <;> simp only [keep,ite_true,ite_false,List.mem_cons] <;> grind
      · have ne : z ≠ x := by intro eq; subst z; omega
        by_cases keep : x.event = initial <;> simp only [keep,ite_true,ite_false,List.mem_cons] <;> grind
  · intros; omega

private theorem compact_tie (x y : Timed Nat S) (eq : x.atTime = y.atTime)
    (order : (x :: y :: xs).Pairwise fun a b => a.atTime ≤ b.atTime) :
    compact initial (x :: y :: xs) = compact initial (y :: xs) := by
  apply (compact_eq_iff ..).mpr
  intro t
  have tail := (List.pairwise_cons.mp order).2
  rw [value_cons _ _ _ order,value_cons x.event _ _ tail,value_cons initial _ _ tail,eq]
  split <;> rfl

private def compactScan (initial : S) (xs acc : Timeline Nat S) : Timeline Nat S :=
  match xs with
  | [] => acc.reverse
  | x :: rest =>
    if rest.head?.any (fun y => x.atTime == y.atTime) then compactScan initial rest acc
    else compactScan x.event rest (if x.event = initial then acc else x :: acc)

private theorem compactScan_eq (acc : Timeline Nat S)
    (order : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    compactScan initial xs acc = acc.reverse ++ compact initial xs ∧
      (compact initial xs).Sublist xs := by
  induction xs generalizing initial acc with
  | nil => simp [compactScan,compact,TimeOrder.distinctTicks,TimeOrder.sort,distinctFirst_eq]
  | cons x xs ih =>
    obtain ⟨early,tail⟩ := List.pairwise_cons.mp order
    rw [compactScan]
    split
    · rename_i tied
      cases xs with
      | nil => simp at tied
      | cons y ys =>
        simp at tied
        rw [compact_tie _ _ _ _ tied order]
        obtain ⟨eq,sub⟩ := ih initial acc tail
        exact ⟨eq,sub.cons x⟩
    · rename_i separate
      have strict (y) (mem : y ∈ xs) : x.atTime < y.atTime := by
        cases xs with
        | nil => simp at mem
        | cons z zs =>
          simp at separate
          have lt := Nat.lt_of_le_of_ne (early z List.mem_cons_self) separate
          rcases List.mem_cons.mp mem with rfl | m
          · exact lt
          · exact Nat.lt_of_lt_of_le lt ((List.pairwise_cons.mp tail).1 y m)
      obtain ⟨eq,sub⟩ := ih x.event (if x.event = initial then acc else x :: acc) tail
      rw [eq,compact_head _ _ _ strict tail]
      split
      · exact ⟨rfl,sub.cons x⟩
      · exact ⟨by simp,sub.cons_cons x⟩

/-- Compacting chronological input only drops assignments. It never moves a
retained write to another tick or synthesizes a replacement. -/
theorem compact_sublist (order : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    (compact initial xs).Sublist xs :=
  (compactScan_eq initial xs [] order).2

omit [DecidableEq S] in
private theorem sort_value (t : Nat) :
    valueAt initial (xs.mergeSort noLater) t = valueAt initial xs t := by
  have sorted := sort_ordered xs
  simp only [valueAt,List.mergeSort_of_pairwise (le := noLater)
    (sorted.imp (by simp [noLater]))]

/-- Every compacted assignment comes from the stable chronological input. -/
theorem compact_sublist_sort :
    (compact initial xs).Sublist (xs.mergeSort noLater) := by
  rw [← (compact_eq_iff ..).mpr (sort_value initial xs)]
  exact compact_sublist _ _ (sort_ordered xs)

private def compactFast := compactScan initial (TimeOrder.sort Timed.atTime xs) []

@[csimp] private theorem compact_fast : @compact = @compactFast := by
  funext S inst initial xs
  unfold compactFast
  rw [(compactScan_eq _ _ _ (TimeOrder.sort_ordered Timed.atTime xs)).1,List.reverse_nil,List.nil_append]
  exact ((compact_eq_iff ..).mpr (sort_value initial xs)).symm

end

end Gamelib.Timed
