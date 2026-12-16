namespace Gamelib.SublistCost

variable {A : Type} (cost : A → Nat)

private def limit (cap : Nat) (result : Option (List A)) :=
  (result.map fun xs => (xs.map cost).sum).getD cap

-- The strict cap lets the second branch discard ties, even for zero-cost entries.
private def search : List A → (List A → Bool) → Nat → Option (List A)
  | [], accept, cap => if 0 < cap && accept [] then some [] else none
  | x :: xs, accept, cap =>
    if cap = 0 then none else
    let skip := search xs accept cap
    let bound := limit cost cap skip
    if cost x < bound then
      match search xs (fun ys => accept (x :: ys)) (bound - cost x) with
      | some ys => some (x :: ys)
      | none => skip
    else skip

private def Best (xs : List A) (accept : List A → Bool) (cap : Nat)
    (result : Option (List A)) :=
  (∀ ys, result = some ys → ys.Sublist xs ∧ accept ys ∧ (ys.map cost).sum < cap) ∧
  ∀ ys, ys.Sublist xs → accept ys → limit cost cap result ≤ (ys.map cost).sum

private theorem search_best (xs : List A) (accept : List A → Bool) (cap : Nat) :
    Best cost xs accept cap (search cost xs accept cap) := by
  induction xs generalizing accept cap with
  | nil =>
    cases h : accept [] <;> by_cases z : cap = 0 <;>
      simp [Best,search,limit,h,z,Nat.pos_of_ne_zero]
  | cons x xs ih =>
    simp only [search]
    split
    · subst cap
      simp [Best,limit]
    let skip := search cost xs accept cap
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
      cases e : search cost xs (fun ys => accept (x :: ys)) (bound - cost x) with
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
  search cost xs accept (budget + 1)

theorem cheapest_spec (xs : List A) (accept : List A → Bool) (budget : Nat) :
    match cheapest? cost xs accept budget with
    | none => ∀ ys, ys.Sublist xs → accept ys → budget < (ys.map cost).sum
    | some ys => ys.Sublist xs ∧ accept ys ∧ (ys.map cost).sum ≤ budget ∧
        ∀ zs, zs.Sublist xs → accept zs → (ys.map cost).sum ≤ (zs.map cost).sum := by
  have h := search_best cost xs accept (budget + 1)
  unfold cheapest?
  cases e : search cost xs accept (budget + 1) <;> rw [e] at h
  · exact h.2
  · obtain ⟨sub,ok,lt⟩ := h.1 _ rfl
    exact ⟨sub,ok,Nat.le_of_lt_succ lt,h.2⟩

theorem cheapest_empty (xs : List A) (accept : List A → Bool) (budget : Nat)
    (ok : accept []) : cheapest? cost xs accept budget = some [] := by
  unfold cheapest?
  induction xs with
  | nil => simp [search,ok]
  | cons x xs ih => simp [search,ih,limit]

-- At entry the chosen prefix fits and taking every remaining entry suffices.
-- Skipping changes only the upper endpoint. Taking changes only the lower one.
private def between : List A → (List A → Bool) → (List A → Bool) → Nat → Option (List A)
  | [], _, _, cap => if cap = 0 then none else some []
  | x :: xs, enough, fits, cap =>
    if cap = 0 then none else
    let skip := if enough xs then between xs enough fits cap else none
    let bound := limit cost cap skip
    if cost x < bound && fits [x] then
      match between xs (fun ys => enough (x :: ys)) (fun ys => fits (x :: ys)) (bound - cost x) with
      | some ys => some (x :: ys)
      | none => skip
    else skip

private theorem outside (xs : List A) (enough fits : List A → Bool) (cap : Nat)
    (up : ∀ ys zs : List A, ys.Sublist zs → enough ys → enough zs)
    (down : ∀ ys zs : List A, ys.Sublist zs → fits zs → fits ys)
    (bad : ¬ (fits [] ∧ enough xs)) :
    search cost xs (fun ys => enough ys && fits ys) cap = none := by
  cases e : search cost xs (fun ys => enough ys && fits ys) cap with
  | none => rfl
  | some ys =>
    obtain ⟨sub,hit,_⟩ := (search_best cost _ _ _).1 ys e
    rw [Bool.and_eq_true] at hit
    exact absurd ⟨down _ _ (List.nil_sublist _) hit.2,up _ _ sub hit.1⟩ bad

private theorem between_eq (xs : List A) (enough fits : List A → Bool) (cap : Nat)
    (up : ∀ ys zs : List A, ys.Sublist zs → enough ys → enough zs)
    (down : ∀ ys zs : List A, ys.Sublist zs → fits zs → fits ys)
    (low : fits []) (high : enough xs) :
    between cost xs enough fits cap =
      search cost xs (fun ys => enough ys && fits ys) cap := by
  induction xs generalizing enough fits cap with
  | nil => cases cap <;> simp [between,search,low,high]
  | cons x xs ih =>
    have left : (if enough xs then between cost xs enough fits cap else none) =
        search cost xs (fun ys => enough ys && fits ys) cap := by
      split
      · exact ih enough fits cap up down low ‹_›
      · exact (outside cost xs enough fits cap up down (by simp_all)).symm
    let more := fun ys => enough (x :: ys)
    let room := fun ys => fits (x :: ys)
    have grow : ∀ ys zs, ys.Sublist zs → more ys → more zs :=
      fun _ _ sub => up _ _ (sub.cons_cons _)
    have shrink : ∀ ys zs, ys.Sublist zs → room zs → room ys :=
      fun _ _ sub => down _ _ (sub.cons_cons _)
    rw [between,search,left]
    by_cases good : fits [x]
    · have right (n) := ih more room n grow shrink good high
      unfold more room at right
      simp only [good,Bool.and_true,decide_eq_true_eq,right]
    · have miss (n) := outside cost xs more room n grow shrink
        (fun ok => good ok.1)
      unfold more room at miss
      simp [good,miss]

/-- Require both a minimum and a capacity constraint. The minimum must
survive additions and capacity must survive removals. Each branch rechecks
only the endpoint changed by the decision. -/
def cheapestBetween? (xs : List A) (enough fits : List A → Bool) (budget : Nat)
    (_up : ∀ ys zs : List A, ys.Sublist zs → enough ys → enough zs)
    (_down : ∀ ys zs : List A, ys.Sublist zs → fits zs → fits ys) :=
  if !fits [] then none
  else if enough [] then some []
  else if enough xs then between cost xs enough fits (budget + 1)
  else none

theorem cheapestBetween_eq (xs : List A) (enough fits : List A → Bool) (budget : Nat)
    (up : ∀ ys zs : List A, ys.Sublist zs → enough ys → enough zs)
    (down : ∀ ys zs : List A, ys.Sublist zs → fits zs → fits ys) :
    cheapestBetween? cost xs enough fits budget up down =
      cheapest? cost xs (fun ys => enough ys && fits ys) budget := by
  unfold cheapestBetween?
  cases low : fits [] with
  | false => exact (outside cost xs enough fits _ up down (by simp [low])).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split
    · exact (cheapest_empty cost xs (fun ys => enough ys && fits ys) budget (by simp_all)).symm
    split
    · exact between_eq cost xs enough fits _ up down low ‹_›
    · exact (outside cost xs enough fits _ up down (by simp_all)).symm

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
