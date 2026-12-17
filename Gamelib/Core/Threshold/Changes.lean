namespace Gamelib.Threshold

section Changes
variable {α : Type u} [DecidableEq α] (value : Nat → α)

-- Report changes in (lo, hi]. Pass both endpoint values down so each midpoint
-- is evaluated once, even when both halves contain changes.
private def changes (lo hi : Nat) (left right : α) : List (Nat × α) :=
  if left = right then []
  else if lo + 1 < hi then
    let mid := (lo + hi) / 2
    let v := value mid
    changes lo mid left v ++ changes mid hi v right
  else [(hi,right)]
termination_by hi - lo
decreasing_by all_goals omega

private theorem changes_spec
    (flat : ∀ a b k, a ≤ k → k ≤ b → value a = value b → value k = value a)
    (lo hi : Nat) (le : lo ≤ hi) :
    let xs := changes value lo hi (value lo) (value hi)
    xs.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ x, x ∈ xs ↔ lo < x.1 ∧ x.1 ≤ hi ∧ x.2 = value x.1 ∧ value (x.1-1) ≠ value x.1 := by
  rw [changes]
  split
  · rename_i same
    refine ⟨by simp,fun x => ⟨by simp,?_⟩⟩
    rintro ⟨lt,ub,_,diff⟩
    exact False.elim (diff ((flat lo hi _ (by omega) (by omega) same).trans
      (flat lo hi _ (by omega) ub same).symm))
  · rename_i diff
    split
    · let mid := (lo+hi)/2
      obtain ⟨ls,lm⟩ := changes_spec flat lo mid (by unfold mid; omega)
      obtain ⟨rs,rm⟩ := changes_spec flat mid hi (by unfold mid; omega)
      refine ⟨List.pairwise_append.mpr ⟨ls,rs,?_⟩,?_⟩
      · intro x hx y hy
        exact Nat.lt_of_le_of_lt ((lm x).mp hx).2.1 ((rm y).mp hy).1
      intro x
      rw [List.mem_append,lm,rm]
      have bounds : lo ≤ mid ∧ mid ≤ hi := by unfold mid; omega
      grind
    · have eq : hi = lo + 1 := by
        have ne : lo ≠ hi := fun e => diff (congrArg value e)
        omega
      subst hi
      refine ⟨by simp,?_⟩
      rintro ⟨k,v⟩
      simp only [List.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨by omega,by omega,rfl,by simpa using diff⟩
      · rintro ⟨lt,ub,rfl,_⟩
        have e : k = lo + 1 := by omega
        exact ⟨e,congrArg value e⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Return the value at zero and each subsequent change through the inclusive cap.
Equal endpoint values must imply constancy between them. -/
def changePoints (cap : Nat) : List (Nat × α) :=
  let first := value 0
  (0,first) :: (if cap = 0 then [] else changes value 0 cap first (value cap))

theorem changePoints_spec
    (flat : ∀ a b k, a ≤ k → k ≤ b → value a = value b → value k = value a)
    (cap : Nat) :
    (changePoints value cap).Pairwise (fun x y => x.1 < y.1) ∧
    ∀ k v, (k,v) ∈ changePoints value cap ↔
      k ≤ cap ∧ v = value k ∧ (k = 0 ∨ value (k-1) ≠ value k) := by
  have eq : changePoints value cap =
      (0,value 0) :: changes value 0 cap (value 0) (value cap) := by
    by_cases h : cap = 0
    · simp [changePoints,h,changes]
    · simp [changePoints,h]
  obtain ⟨sorted,mem⟩ := changes_spec value flat 0 cap (Nat.zero_le _)
  rw [eq]
  refine ⟨List.pairwise_cons.mpr ⟨fun x h => ((mem x).mp h).1,sorted⟩,?_⟩
  intro k v
  rw [List.mem_cons,mem,Prod.mk.injEq]
  dsimp only
  grind

end Changes

end Gamelib.Threshold
