namespace Gamelib.SublistCost

variable {A : Type} (cost : A → Nat)

private def limit (cap : Nat) (result : Option (List A)) :=
  (result.map fun xs => (xs.map cost).sum).getD cap

-- The strict cap lets the second branch discard ties, even for zero-cost entries.
private def search : (List A → List A → Bool) → List A → (List A → Bool) → Nat → Option (List A)
  | _, [], accept, cap => if 0 < cap && accept [] then some [] else none
  | possible, x :: xs, accept, cap =>
    if cap = 0 then none else
    if !possible [] (x :: xs) then none else
    let skip := search possible xs accept cap
    let bound := limit cost cap skip
    if cost x < bound then
      match search (fun lo hi => possible (x :: lo) (x :: hi)) xs (fun ys => accept (x :: ys)) (bound - cost x) with
      | some ys => some (x :: ys)
      | none => skip
    else skip

private def Best (xs : List A) (accept : List A → Bool) (cap : Nat)
    (result : Option (List A)) :=
  (∀ ys, result = some ys → ys.Sublist xs ∧ accept ys ∧ (ys.map cost).sum < cap) ∧
  ∀ ys, ys.Sublist xs → accept ys → limit cost cap result ≤ (ys.map cost).sum

private theorem search_best (xs : List A) (accept : List A → Bool) (cap : Nat) :
    Best cost xs accept cap (search cost (fun _ _ => true) xs accept cap) := by
  induction xs generalizing accept cap with
  | nil =>
    cases h : accept [] <;> by_cases z : cap = 0 <;>
      simp [Best,search,limit,h,z,Nat.pos_of_ne_zero]
  | cons x xs ih =>
    simp only [search,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split
    · subst cap
      simp [Best,limit]
    let skip := search cost (fun _ _ => true) xs accept cap
    let bound := limit cost cap skip
    have left : Best cost xs accept cap skip := ih accept cap
    have le : bound ≤ cap := by
      cases e : skip with
      | none => simp [bound,limit,e]
      | some ys => simpa [bound,limit,e] using Nat.le_of_lt (left.1 ys e).2.2
    have keep (high : ∀ ys, ys.Sublist xs → accept (x :: ys) →
        bound ≤ cost x + (ys.map cost).sum) :
        Best cost (x :: xs) accept cap skip := by
      constructor
      · intro ys e
        obtain ⟨sub,ok,lt⟩ := left.1 ys e
        exact ⟨sub.cons _,ok,lt⟩
      · intro ys sub ok
        cases sub with
        | cons _ sub => exact left.2 _ sub ok
        | cons_cons _ sub => simpa using high _ sub ok
    split
    · have right := ih (fun ys => accept (x :: ys)) (bound - cost x)
      cases e : search cost (fun _ _ => true) xs (fun ys => accept (x :: ys)) (bound - cost x) with
      | none =>
        rw [e] at right
        apply keep
        intro ys sub ok
        have low := right.2 ys sub ok
        simp only [limit,Option.map_none,Option.getD_none] at low
        omega
      | some zs =>
        rw [e] at right
        obtain ⟨sub,ok,lt⟩ := right.1 zs rfl
        constructor
        · intro ys eq
          cases Option.some.inj eq
          exact ⟨sub.cons_cons _,ok,by simp; omega⟩
        · intro ys s good
          simp only [limit,Option.map_some,Option.getD_some,List.map_cons,List.sum_cons]
          cases s with
          | cons _ s =>
            have low : bound ≤ (ys.map cost).sum := left.2 _ s good
            omega
          | cons_cons _ s =>
            have low := right.2 _ s good
            simpa [limit] using Nat.add_le_add_left low (cost x)
    · apply keep
      have high : ¬ cost x < bound := by assumption
      intros
      omega

/-- Find a minimum-cost accepted subsequence within an inclusive budget.
On ties, prefer skipping the earliest entry where the choices differ. -/
def cheapest? (xs : List A) (accept : List A → Bool) (budget : Nat) :=
  search cost (fun _ _ => true) xs accept (budget + 1)

theorem cheapest_spec (xs : List A) (accept : List A → Bool) (budget : Nat) :
    match cheapest? cost xs accept budget with
    | none => ∀ ys, ys.Sublist xs → accept ys → budget < (ys.map cost).sum
    | some ys => ys.Sublist xs ∧ accept ys ∧ (ys.map cost).sum ≤ budget ∧
        ∀ zs, zs.Sublist xs → accept zs → (ys.map cost).sum ≤ (zs.map cost).sum := by
  have h := search_best cost xs accept (budget + 1)
  unfold cheapest?
  cases e : search cost (fun _ _ => true) xs accept (budget + 1) <;> rw [e] at h
  · exact h.2
  · obtain ⟨sub,ok,lt⟩ := h.1 _ rfl
    exact ⟨sub,ok,Nat.le_of_lt_succ lt,h.2⟩

theorem cheapest_empty (xs : List A) (accept : List A → Bool) (budget : Nat)
    (ok : accept []) : cheapest? cost xs accept budget = some [] := by
  unfold cheapest?
  induction xs with
  | nil => simp [search,ok]
  | cons x xs ih => simp [search,ih,limit]

/-- Require both a minimum and a capacity constraint. The minimum must
survive additions and capacity must survive removals. -/
def cheapestBetween? (xs : List A) (enough fits : List A → Bool) (budget : Nat)
    (_up : ∀ ys zs : List A, ys.Sublist zs → enough ys → enough zs)
    (_down : ∀ ys zs : List A, ys.Sublist zs → fits zs → fits ys) :=
  if enough [] && fits [] then some [] else
    search cost (fun lo hi => fits lo && enough hi) xs
      (fun ys => enough ys && fits ys) (budget + 1)

theorem cheapestBetween_eq (xs : List A) (enough fits : List A → Bool) (budget : Nat)
    (up : ∀ ys zs : List A, ys.Sublist zs → enough ys → enough zs)
    (down : ∀ ys zs : List A, ys.Sublist zs → fits zs → fits ys) :
    cheapestBetween? cost xs enough fits budget up down =
      cheapest? cost xs (fun ys => enough ys && fits ys) budget := by
  unfold cheapestBetween?
  split
  · exact (cheapest_empty cost xs (fun ys => enough ys && fits ys) budget ‹_›).symm
  unfold cheapest?
  rename_i rejected
  clear rejected
  generalize budget + 1 = cap
  induction xs generalizing enough fits cap with
  | nil => rfl
  | cons x xs ih =>
    by_cases ok : (fits [] && enough (x :: xs)) = true
    · have left := ih enough fits up down cap
      have right := ih (fun ys => enough (x :: ys)) (fun ys => fits (x :: ys))
        (fun _ _ sub => up _ _ (sub.cons_cons _))
        (fun _ _ sub => down _ _ (sub.cons_cons _))
        (limit cost cap (search cost (fun _ _ => true) xs (fun ys => enough ys && fits ys) cap) - cost x)
      simp only [search,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,left,right]
    · have miss : search cost (fun _ _ => true) (x :: xs)
          (fun ys => enough ys && fits ys) cap = none := by
        cases e : search cost (fun _ _ => true) (x :: xs)
            (fun ys => enough ys && fits ys) cap with
        | none => rfl
        | some ys =>
          obtain ⟨sub,hit,_⟩ := (search_best cost _ _ _).1 ys e
          simp only [Bool.and_eq_true] at hit ok
          exact absurd ⟨down _ _ (List.nil_sublist _) hit.2,up _ _ sub hit.1⟩ ok
      rw [miss]
      simp only [search,Bool.eq_false_iff.mpr ok,Bool.not_false,↓reduceIte,ite_self]

/-- For upward-closed acceptance, reject a branch as soon as even taking
all remaining entries fails. -/
def cheapestUpward? (xs : List A) (accept : List A → Bool) (budget : Nat)
    (up : ∀ ys zs : List A, ys.Sublist zs → accept ys → accept zs) :=
  cheapestBetween? cost xs accept (fun _ => true) budget up (by simp)

theorem cheapestUpward_eq (xs : List A) (accept : List A → Bool) (budget : Nat)
    (up : ∀ ys zs : List A, ys.Sublist zs → accept ys → accept zs) :
    cheapestUpward? cost xs accept budget up = cheapest? cost xs accept budget := by
  simp [cheapestUpward?,cheapestBetween_eq]

end Gamelib.SublistCost
