namespace Gamelib.Pareto

variable {A : Type} (better : A → A → Bool)

/-- Keep incomparable choices in input order. For equivalent choices the last wins.
`better x y` means x is at least as good as y on every criterion. -/
def frontier : List A → List A
  | [] => []
  | x :: xs =>
    let tail := frontier xs
    if tail.any (better · x) then tail
    else x :: tail.filter (fun y => !better x y)

theorem subset (xs : List A) : frontier better xs ⊆ xs := by
  induction xs with
  | nil => simp [frontier]
  | cons x xs ih =>
    rw [frontier]
    split
    · exact fun _ h => List.mem_cons_of_mem _ (ih h)
    · intro y m
      rcases List.mem_cons.mp m with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp h).1)

theorem frontier_congr {p q : A → A → Bool} (xs : List A)
    (eq : ∀ a ∈ xs, ∀ b ∈ xs, p a b = q a b) : frontier p xs = frontier q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := subset q xs
    have any : (frontier q xs).any (p · x) = (frontier q xs).any (q · x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact exists_congr fun y => and_congr_right fun m => by
        rw [eq y (List.mem_cons_of_mem _ (tail m)) x (by simp)]
    have keep := List.filter_congr (l := frontier q xs) (p := fun y => !p x y)
      (q := fun y => !q x y) fun y m => by
        rw [eq x (by simp) y (List.mem_cons_of_mem _ (tail m))]
    simp only [frontier,ih (fun a ha b hb =>
      eq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)),any,keep]

theorem pairwise (xs : List A) :
    (frontier better xs).Pairwise (fun x y => ¬better x y ∧ ¬better y x) := by
  induction xs with
  | nil => simp [frontier]
  | cons x xs ih =>
    rw [frontier]
    split
    · exact ih
    · rename_i miss
      refine List.pairwise_cons.mpr ⟨?_,ih.filter _⟩
      intro y h
      obtain ⟨mem,no⟩ := List.mem_filter.mp h
      exact ⟨by simpa using no,fun yes => miss (List.any_eq_true.mpr ⟨y,mem,yes⟩)⟩

/-- A reflexive, transitive comparison leaves a representative for every input. -/
theorem covers (refl : ∀ x, better x x)
    (trans : ∀ {x y z}, better x y → better y z → better x z) (xs : List A) :
    ∀ x ∈ xs, ∃ y ∈ frontier better xs, better y x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [frontier]
    intro y m
    split
    · rename_i hit
      rcases List.mem_cons.mp m with rfl | h
      · exact List.any_eq_true.mp hit
      · exact ih y h
    · rcases List.mem_cons.mp m with rfl | h
      · exact ⟨y,by simp,refl y⟩
      obtain ⟨z,mem,le⟩ := ih y h
      by_cases yes : better x z
      · exact ⟨x,by simp,trans yes le⟩
      · exact ⟨z,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,by simp [yes]⟩),le⟩

theorem eq_of_pairwise {xs : List A}
    (pairs : xs.Pairwise (fun x y => ¬better x y ∧ ¬better y x)) {x y : A}
    (hx : x ∈ xs) (hy : y ∈ xs) (le : better x y) : x = y := by
  let R := fun a b => better a b → a = b
  have fw : xs.Pairwise R :=
    pairs.imp fun h yes => False.elim (h.1 yes)
  have bw : xs.Pairwise (flip R) :=
    pairs.imp fun h yes => False.elim (h.2 yes)
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) fw bw hx hy le

theorem eq_of_better {xs : List A} {x y : A}
    (hx : x ∈ frontier better xs) (hy : y ∈ frontier better xs) (le : better x y) :
    x = y :=
  eq_of_pairwise better (pairwise better xs) hx hy le

end Gamelib.Pareto
