import Gamelib.Core.Foundation.Sum

/-! Minimize the cost of missed preferences using a supplied feasibility solver. -/

namespace Gamelib.Preference

variable {A R : Type} (solve : List R → Option A) (holds : R → A → Bool)
  (cost : R → Nat) (base : A → Prop)

def Satisfies (required : List R) (x : A) :=
  base x ∧ ∀ r ∈ required, holds r x

/-- A solver supplies a valid witness or rules out every witness. -/
def SolverSpec := ∀ rs, match solve rs with
  | some x => Satisfies holds base rs x
  | none => ∀ x, ¬ Satisfies holds base rs x

def missed (prefs : List R) (x : A) := prefs.filter fun r => !holds r x

def penalty (prefs : List R) (x : A) := ((missed holds prefs x).map cost).sum

private def penaltyTR (prefs : List R) (x : A) := sumBy cost (missed holds prefs x)

@[csimp] private theorem penalty_fast : @penalty = @penaltyTR := rfl

theorem penalty_cons (r : R) (rest : List R) (x : A) :
    penalty holds cost (r :: rest) x =
      if holds r x then penalty holds cost rest x else cost r + penalty holds cost rest x := by
  cases h : holds r x <;> simp [penalty,missed,h]


theorem penalty_le (prefs : List R) (x : A) :
    penalty holds cost prefs x ≤ (prefs.map cost).sum := by
  induction prefs with
  | nil => simp [penalty,missed]
  | cons r rest ih =>
    rw [penalty_cons,List.map_cons,List.sum_cons]
    split <;> omega

-- A feasible witness avoids solving again when the next preference is relaxed.
private def search (required : List R) (witness : A) : List R → A × Nat
  | [] => (witness,0)
  | r :: rest =>
    match solve (r :: required) with
    | none =>
      let alt := search required witness rest
      (alt.1,cost r + alt.2)
    | some x =>
      let best := search (r :: required) x rest
      if best.2 ≤ cost r then best
      else
        let alt := search required witness rest
        if best.2 ≤ cost r + alt.2 then best else (alt.1,cost r + alt.2)

private theorem search_spec (ok : SolverSpec solve holds base)
    (required : List R) (witness : A) (valid : Satisfies holds base required witness)
    (prefs : List R) :
    let result := search solve cost required witness prefs
    Satisfies holds base required result.1 ∧ penalty holds cost prefs result.1 ≤ result.2 ∧
    ∀ y, Satisfies holds base required y → result.2 ≤ penalty holds cost prefs y := by
  induction prefs generalizing required witness with
  | nil => exact ⟨valid,Nat.le_refl _,fun _ _ => Nat.zero_le _⟩
  | cons r rest ih =>
    have alt := ih required witness valid
    have check := ok (r :: required)
    rw [search]
    cases h : solve (r :: required) <;> rw [h] at check
    · refine ⟨alt.1,?_,?_⟩
      · rw [penalty_cons]
        have := alt.2.1
        dsimp only
        split <;> omega
      · intro y vy
        have no : ¬ holds r y := fun yes =>
          check y ⟨vy.1,List.forall_mem_cons.mpr ⟨yes,vy.2⟩⟩
        rw [penalty_cons,ite_eq_right no]
        exact Nat.add_le_add_left (alt.2.2 y vy) _
    · rename_i x
      have best := ih (r :: required) x check
      let b := search solve cost (r :: required) x rest
      let a := search solve cost required witness rest
      have lower (y : A) (vy : Satisfies holds base required y) :
          min b.2 (cost r + a.2) ≤ penalty holds cost (r :: rest) y := by
        rw [penalty_cons]
        split
        · rename_i yes
          exact Nat.le_trans (Nat.min_le_left ..)
            (best.2.2 y ⟨vy.1,List.forall_mem_cons.mpr ⟨yes,vy.2⟩⟩)
        · exact Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add_left (alt.2.2 y vy) _)
      have keep (le : b.2 ≤ cost r + a.2) :
          Satisfies holds base required b.1 ∧ penalty holds cost (r :: rest) b.1 ≤ b.2 ∧
          ∀ y, Satisfies holds base required y → b.2 ≤ penalty holds cost (r :: rest) y := by
        obtain ⟨yes,more⟩ := List.forall_mem_cons.mp best.1.2
        refine ⟨⟨best.1.1,more⟩,?_,fun y vy => by simpa [Nat.min_eq_left le] using lower y vy⟩
        rw [penalty_cons,ite_eq_left yes]
        exact best.2.1
      dsimp only
      split
      · rename_i le
        exact keep (Nat.le_trans le (Nat.le_add_right ..))
      split
      · exact keep (by assumption)
      · rename_i lt
        have le : cost r + a.2 ≤ b.2 := Nat.le_of_not_ge lt
        refine ⟨alt.1,?_,fun y vy => by simpa [Nat.min_eq_right le] using lower y vy⟩
        rw [penalty_cons]
        have := alt.2.1
        dsimp only
        split <;> omega

private def charge (n : Nat) (result : A × Nat) := (result.1,n + result.2)

private theorem charge_choice (n w : Nat) (keep drop : A × Nat) :
    (if (charge n keep).2 ≤ w then charge n keep
     else if (charge n keep).2 ≤ w + (charge n drop).2 then charge n keep
     else charge w (charge n drop)) =
    charge n (if keep.2 ≤ w then keep else if keep.2 ≤ w + drop.2 then keep
      else charge w drop) := by
  unfold charge
  dsimp only
  grind

private theorem possible_sub (ok : SolverSpec solve holds base)
    {xs ys : List R} (sub : xs ⊆ ys) {y : A} (hit : solve ys = some y) :
    ∃ x, solve xs = some x := by
  have hx := ok xs
  have hy := ok ys
  rw [hit] at hy
  cases h : solve xs with
  | some x => exact ⟨x,rfl⟩
  | none =>
    rw [h] at hx
    exact (hx y ⟨hy.1,fun r m => hy.2 r (sub m)⟩).elim

private theorem search_all (ok : SolverSpec solve holds base)
    (required prefs : List R) {x y : A} (start : solve required = some x)
    (hit : solve (prefs.reverse ++ required) = some y) :
    search solve cost required x prefs = (y,0) := by
  induction prefs generalizing required x with
  | nil => simp [start] at hit; simp [search,hit]
  | cons r rest ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hit
    obtain ⟨z,h⟩ := possible_sub solve holds base ok (xs := r :: required)
      (fun _ m => List.mem_append_right _ m) hit
    rw [search,h]
    simp [ih _ h hit]

private theorem search_partition (ok : SolverSpec solve holds base)
    (test : R → Bool) (required prefs : List R) (x : A)
    (forced : ∀ r, test r = false → solve (r :: required) = none) :
    search solve cost required x prefs =
      charge (((prefs.filter (not ∘ test)).map cost).sum)
        (search solve cost required x (prefs.filter test)) := by
  induction prefs generalizing required x with
  | nil => simp [search,charge]
  | cons r rest ih =>
    cases t : test r
    · simp only [List.filter_cons,Function.comp_apply,t,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
      rw [search,forced r t,ih required x forced]
      simp [charge,Nat.add_assoc]
    · simp only [List.filter_cons,Function.comp_apply,t,Bool.not_true,ite_true,
        Bool.false_eq_true,ite_false]
      rw [search,search]
      cases h : solve (r :: required) with
      | none =>
        rw [ih required x forced]
        simp [charge,Nat.add_left_comm]
      | some y =>
        have more : ∀ q, test q = false → solve (q :: r :: required) = none := by
          intro q no
          cases e : solve (q :: r :: required) with
          | none => rfl
          | some z =>
            obtain ⟨_,hit⟩ := possible_sub solve holds base ok (xs := q :: required)
              (by simp [List.subset_def]; grind) e
            rw [forced q no] at hit
            contradiction
        dsimp only
        rw [ih (r :: required) y more,ih required x forced]
        exact charge_choice _ _ _ _

-- Check all remaining preferences together, then remove individually impossible
-- ones before branching. Keep the same request order as the reference search.
private def pruned : Nat → List R → A → List R → A × Nat
  | 0, _, x, _ => (x,0)
  | fuel+1, required, x, prefs =>
    match solve (prefs.reverse ++ required) with
    | some y => (y,0)
    | none =>
      let parts := prefs.partition fun r => (solve (r :: required)).isSome
      let fixed := sumBy cost parts.2
      match parts.1 with
      | [] => (x,fixed)
      | r :: rest =>
        match solve (r :: required) with
        | none => (x,fixed)
        | some y =>
          let best := pruned fuel (r :: required) y rest
          if best.2 ≤ cost r then charge fixed best
          else
            let alt := pruned fuel required x rest
            if best.2 ≤ cost r + alt.2 then charge fixed best
            else charge fixed (charge (cost r) alt)

private theorem pruned_eq (ok : SolverSpec solve holds base)
    (fuel : Nat) (required prefs : List R) {x : A} (start : solve required = some x)
    (len : prefs.length ≤ fuel) :
    pruned solve cost fuel required x prefs = search solve cost required x prefs := by
  induction fuel generalizing required prefs x with
  | zero =>
    have empty : prefs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst prefs
    rfl
  | succ fuel ih =>
    rw [pruned]
    cases all : solve (prefs.reverse ++ required) with
    | some y => exact (search_all solve holds cost base ok required prefs start all).symm
    | none =>
      let test := fun r => (solve (r :: required)).isSome
      rw [search_partition solve holds cost base ok test required prefs x
        (by simp [test]),List.partition_eq_filter_filter]
      dsimp only
      cases h : prefs.filter test with
      | nil => simp [search,charge,test]
      | cons r rest =>
        have small := List.length_filter_le test prefs
        rw [h,List.length_cons] at small
        have mem : r ∈ prefs.filter test := by rw [h]; simp
        obtain ⟨y,hit⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp mem).2
        have le : rest.length ≤ fuel := by omega
        simp only [hit,search,ih _ _ hit le,ih _ _ start le]
        split <;> first | rfl | split <;> rfl

/-- Minimize the cost of unmet preferences with a caller-supplied feasibility solver.
Equal costs favor the earlier preference. -/
def minimize (required prefs : List R) :=
  (solve required).map fun x => pruned solve cost prefs.length required x prefs

theorem minimize_spec (ok : SolverSpec solve holds base) (required prefs : List R) :
    match minimize solve cost required prefs with
    | none => ∀ x, ¬ Satisfies holds base required x
    | some (x,total) => Satisfies holds base required x ∧ total = penalty holds cost prefs x ∧
        ∀ y, Satisfies holds base required y → total ≤ penalty holds cost prefs y := by
  unfold minimize
  have check := ok required
  cases h : solve required <;> rw [h] at check
  · exact check
  · rename_i x
    simp only [Option.map_some,pruned_eq solve holds cost base ok _ required prefs h (Nat.le_refl _)]
    have spec := search_spec solve holds cost base ok required x check prefs
    exact ⟨spec.1,Nat.le_antisymm (spec.2.2 _ spec.1) spec.2.1,spec.2.2⟩

end Gamelib.Preference
