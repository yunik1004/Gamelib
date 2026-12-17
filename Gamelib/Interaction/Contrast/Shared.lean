import Gamelib.Interaction.Contrast.Basic

/-! Choose one opaque text luminance across closed ranges of linear-light backgrounds. -/

namespace Gamelib.Contrast

private def light (r : Rat) (p : Rat × Rat) := r * (p.2 + 1/20) - 1/20
private def dark (r : Rat) (p : Rat × Rat) (x : Rat) := r * (x + 1/20) ≤ p.1 + 1/20
private def fits (r : Rat) (p : Rat × Rat) (x : Rat) :=
  r = 1 ∨ dark r p x ∨ light r p ≤ x

private theorem fits_iff (r : Rat) (p : Rat × Rat) (x : Rat)
    (valid : (Contrast.mk x p.1 p.2 r).valid) :
    fits r p x ↔ (Contrast.mk x p.1 p.2 r).passes := by
  rw [passes_iff, and_iff_right valid]
  simp [Contrast.valid] at valid
  dsimp only [fits,dark,light]
  constructor
  · intro ok b lo hi
    rw [ratio_ge_either (by grind) (by grind) (by grind)]
    have := Rat.mul_le_mul_of_nonneg_left (c := r)
      (show b + 1/20 ≤ p.2 + 1/20 by grind) (by grind)
    rcases ok with rfl | ok
    · simp; grind
    · grind
  · intro ok
    by_cases lower : x ≤ p.1
    · have h := ok p.1 (Rat.le_refl) (by grind)
      rw [ratio_ge_iff (by grind) (by grind),ite_eq_left lower] at h
      exact .inr (.inl h)
    by_cases higher : p.2 < x
    · have h := ok p.2 (by grind) (Rat.le_refl)
      rw [ratio_ge_iff (by grind) (by grind),ite_eq_right (by grind)] at h
      grind
    have h := ok x (by grind) (by grind)
    rw [ratio_ge_iff (by grind) (by grind),ite_eq_left (Rat.le_refl)] at h
    by_cases eq : r = 1
    · exact .inl eq
    have := Rat.mul_lt_mul_of_pos_right (show 1 < r by grind)
      (show 0 < x + 1/20 by grind)
    grind

private instance (r : Rat) (p : Rat × Rat) (x : Rat) : Decidable (fits r p x) := by
  unfold fits dark
  infer_instance

-- Sort by upper endpoint. Each jump then clears the light-ink threshold of
-- every earlier range, including those that previously used dark ink.
private def scan (r : Rat) (xs : List (Rat × Rat)) (start : Rat) : Rat :=
  xs.foldl (fun x p => if fits r p x then x else light r p) start

private theorem scan_spec (r : Rat) (pos : 1 ≤ r) (xs : List (Rat × Rat))
    (sorted : xs.Pairwise (fun p q => p.2 ≤ q.2)) (start : Rat) :
    let ink := scan r xs start
    start ≤ ink ∧ (ink = start ∨ ∃ p ∈ xs, ink = light r p) ∧
    (∀ p ∈ xs, fits r p ink) ∧
    ∀ y, start ≤ y → (∀ p ∈ xs, fits r p y) → ink ≤ y := by
  induction xs generalizing start with
  | nil => simp [scan]
  | cons p xs ih =>
    obtain ⟨ordered,tail⟩ := List.pairwise_cons.mp sorted
    let next := if fits r p start then start else light r p
    obtain ⟨bound,jump,valid,least⟩ := ih tail next
    dsimp only
    rw [show scan r (p :: xs) start = scan r xs next from rfl]
    have step : start ≤ next := by unfold next; split <;> unfold fits at * <;> grind
    refine ⟨Rat.le_trans step bound,?_,?_,?_⟩
    · rcases jump with same | ⟨q,m,eq⟩
      · change scan r xs next = start ∨ _
        rw [same]
        unfold next
        split
        · exact .inl rfl
        · exact .inr ⟨p,by simp,rfl⟩
      · exact .inr ⟨q,List.mem_cons_of_mem _ m,eq⟩
    · rw [List.forall_mem_cons]
      refine ⟨?_,valid⟩
      change fits r p (scan r xs next)
      rcases jump with same | ⟨q,m,eq⟩
      · rw [same]
        unfold next
        split
        · assumption
        · exact .inr (.inr (Rat.le_refl))
      · rw [eq]
        have := ordered q m
        have := Rat.mul_le_mul_of_nonneg_left (c := r)
          (show p.2 + 1/20 ≤ q.2 + 1/20 by grind) (by grind)
        exact .inr (.inr (by unfold light; grind))
    · intro y sy all
      apply least y _ (fun q m => all q (List.mem_cons_of_mem _ m))
      have ok := all p (by simp)
      have := Rat.mul_le_mul_of_nonneg_left (c := r)
        (show start + 1/20 ≤ y + 1/20 by grind) (by grind)
      unfold next
      split <;> unfold fits dark at * <;> grind

variable (backgrounds : List (Rat × Rat)) (minimum : Rat)

/-- The same opaque foreground meets the requested ratio at every luminance
in each closed interval. Invalid ranges, ratios and ink values fail. -/
def SharedInk (ink : Rat) : Prop :=
  1 ≤ minimum ∧ 0 ≤ ink ∧ ink ≤ 1 ∧
    ∀ p ∈ backgrounds, (Contrast.mk ink p.1 p.2 minimum).passes

private def inOrder :=
  backgrounds.mergeSort fun a b => a.2 ≤ b.2

/-- Find the lowest luminance for opaque text in [0,1] that passes every
background range. Use linear-light values. A ratio below one, an invalid
range or an impossible request returns none. An empty list gives zero for
any valid ratio. Sorting the upper endpoints takes O(n log n) comparisons. -/
def sharedInk? : Option Rat :=
  let ink := scan minimum (inOrder backgrounds) 0
  if 1 ≤ minimum && 0 ≤ ink && ink ≤ 1 &&
      backgrounds.all (fun p => (Contrast.mk ink p.1 p.2 minimum).passes) then some ink
  else none

private theorem candidate_le {y : Rat} (ok : SharedInk backgrounds minimum y) :
    let ink := scan minimum (inOrder backgrounds) 0
    SharedInk backgrounds minimum ink ∧ ink ≤ y := by
  obtain ⟨pos,lo,hi,all⟩ := ok
  have sorted : (inOrder backgrounds).Pairwise (fun p q => p.2 ≤ q.2) := by
    have order := List.pairwise_mergeSort (le := fun a b : Rat × Rat => decide (a.2 ≤ b.2))
      (by simp; intros; grind) (by simp; intros; grind) backgrounds
    simpa [inOrder] using order
  obtain ⟨nonneg,_,fit,least⟩ := scan_spec minimum pos _ sorted 0
  have le := least y lo fun p mem => by
    have pass := all p (List.mem_mergeSort.mp mem)
    exact (fits_iff _ _ _ ((passes_iff _).mp pass).1).mpr pass
  refine ⟨⟨pos,nonneg,Rat.le_trans le hi,fun p mem => ?_⟩,le⟩
  have valid := ((passes_iff _).mp (all p mem)).1
  apply (fits_iff _ _ _ _).mp (fit p (List.mem_mergeSort.mpr mem))
  simp [Contrast.valid] at valid ⊢
  grind

/-- The minimum ranges over every rational luminance, including values
between disjoint backgrounds. -/
theorem sharedInk?_spec :
    match sharedInk? backgrounds minimum with
    | none => ∀ ink, ¬ SharedInk backgrounds minimum ink
    | some ink => SharedInk backgrounds minimum ink ∧
        ∀ y, SharedInk backgrounds minimum y → ink ≤ y := by
  unfold sharedInk?
  dsimp only
  split
  · rename_i bad
    intro y ok
    have pass := (candidate_le backgrounds minimum ok).1
    split at bad
    · contradiction
    rename_i invalid
    exact invalid (by simpa [SharedInk,and_assoc] using pass)
  · rename_i good
    split at good
    · rename_i valid
      cases good
      exact ⟨by simpa [SharedInk,and_assoc] using valid,
        fun _ ok => (candidate_le backgrounds minimum ok).2⟩
    · contradiction

end Gamelib.Contrast
