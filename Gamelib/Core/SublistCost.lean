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

-- Store the prefix in reverse order instead of nesting one predicate per choice.
private structure Tests (A : Type) where
  finish : List A → Bool
  skip : List A → List A → Bool
  take : List A → A → Bool

private abbrev Result (A : Type) := Option (List A × Nat)

private def combine (x : A) (price : Nat) (skip : Result A) : Result A → Result A
  | some (ys,total) => some (x :: ys,price + total)
  | none => skip

-- The three frames enter a subtree, try to beat the skipped branch, and
-- restore the selected head. Only an improvement can replace the first result.
private inductive Frame (A : Type) where
  | visit (xs rev : List A) (cap : Nat)
  | retry (x : A) (xs rev : List A) (cap : Nat)
  | join (x : A) (price : Nat) (skip : Result A)

-- Bound the work of a full binary tree. The compiler erases this measure.
private def ticks : List A → Nat
  | [] => 1
  | _ :: xs => 2 * ticks xs + 4

private def work : List (Frame A) → Nat
  | [] => 0
  | .visit xs _ _ :: rest => ticks xs + work rest
  | .retry _ xs _ _ :: rest => ticks xs + 2 + work rest
  | .join .. :: rest => 1 + work rest

private def run (tests : Tests A) : List (Frame A) → Result A → Result A
  | [], result => result
  | .visit [] rev cap :: rest, _ =>
    run tests rest (if 0 < cap && tests.finish rev then some ([],0) else none)
  | .visit (x :: xs) rev cap :: rest, _ =>
    if cap = 0 then run tests rest none else
    let next := Frame.retry x xs rev cap :: rest
    if tests.skip rev xs then run tests (.visit xs rev cap :: next) none
    else run tests next none
  | .retry x xs rev cap :: rest, skip =>
    let bound := (skip.map Prod.snd).getD cap
    if bound = 0 then run tests rest skip else
    let price := cost x
    if price < bound && tests.take rev x then
      run tests (.visit xs (x :: rev) (bound-price) :: .join x price skip :: rest) none
    else run tests rest skip
  | .join x price skip :: rest, take =>
    run tests rest (combine x price skip take)
termination_by stack _ => work stack
decreasing_by all_goals simp [work,ticks] <;> omega

private def solve (tests : Tests A) : List A → List A → Nat → Result A
  | [], rev, cap => if 0 < cap && tests.finish rev then some ([],0) else none
  | x :: xs, rev, cap =>
    if cap = 0 then none else
    let skip := if tests.skip rev xs then solve tests xs rev cap else none
    let bound := (skip.map Prod.snd).getD cap
    if bound = 0 then skip else
    let price := cost x
    if price < bound && tests.take rev x then
      combine x price skip (solve tests xs (x :: rev) (bound-price))
    else skip

private theorem run_visit (tests : Tests A) (xs rev : List A) (cap : Nat)
    (rest : List (Frame A)) :
    run cost tests (.visit xs rev cap :: rest) none =
      run cost tests rest (solve cost tests xs rev cap) := by
  induction xs generalizing rev cap rest with
  | nil => rw [run,solve]
  | cons x xs ih =>
    rw [run,solve]
    split
    · rfl
    dsimp only
    have retry (skip : Result A) :
        run cost tests (.retry x xs rev cap :: rest) skip =
          let bound := (skip.map Prod.snd).getD cap
          if bound = 0 then run cost tests rest skip else
          if cost x < bound && tests.take rev x then
            run cost tests rest (combine x (cost x) skip
              (solve cost tests xs (x :: rev) (bound-cost x)))
          else run cost tests rest skip := by
      rw [run]
      dsimp only
      rw [ih,run]
    split <;> simp only [ih,retry] <;> split <;> first | rfl | split <;> rfl

-- Short searches avoid allocating frames. Check only the first 32 list cells.
private def execute (tests : Tests A) (xs : List A) (cap : Nat) :=
  if (xs.drop 32).isEmpty then solve cost tests xs [] cap else
    run cost tests [.visit xs [] cap] none

private theorem execute_eq (tests : Tests A) (xs : List A) (cap : Nat) :
    execute cost tests xs cap = solve cost tests xs [] cap := by
  rw [execute,run_visit,run,ite_self]

private def charge (xs : List A) := (xs,(xs.map cost).sum)

private theorem charge_limit (cap : Nat) (result : Option (List A)) :
    ((result.map (charge cost)).map Prod.snd).getD cap = limit cost cap result := by
  cases result <;> rfl

private theorem charge_cons (x : A) (skip take : Option (List A)) :
    (match take.map (charge cost) with
     | some (ys,total) => some (x :: ys,cost x + total)
     | none => skip.map (charge cost)) =
    (match take with
     | some ys => some (x :: ys)
     | none => skip).map (charge cost) := by
  cases take <;> simp [charge]

private def ordinary (accept : List A → Bool) : Tests A :=
  ⟨fun rev => accept rev.reverse,fun _ _ => true,fun _ _ => true⟩

private theorem priced_search (xs rev : List A) (accept : List A → Bool) (cap : Nat) :
    solve cost (ordinary accept) xs rev cap =
      (search cost xs (fun ys => accept (rev.reverseAux ys)) cap).map (charge cost) := by
  induction xs generalizing rev cap with
  | nil => simp [solve,ordinary,search,charge,apply_ite,List.reverseAux_eq]
  | cons x xs ih =>
    rw [solve,search]
    simp only [ih,List.reverseAux_cons]
    simp only [ordinary,ite_true,Bool.and_true,decide_eq_true_eq]
    rw [charge_limit]
    split
    · rfl
    split
    · rename_i zero
      simp [zero,-List.reverseAux_eq]
    split
    · exact charge_cons ..
    · rfl

private def searchFast (xs : List A) (accept : List A → Bool) (cap : Nat) :=
  (execute cost (ordinary accept) xs cap).map Prod.fst

@[csimp] private theorem search_fast : @search = @searchFast := by
  funext A cost xs accept cap
  simp [searchFast,execute_eq,priced_search,Function.comp_def,charge]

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

private theorem search_filter (xs : List A) (accept : List A → Bool) (budget : Nat)
    (keep : A → Bool) (cap : Nat) (le : cap ≤ budget + 1)
    (drop : ∀ x ∈ xs, keep x = false → cost x ≤ budget →
      ∀ before after : List A, accept (before ++ x :: after) → accept (before ++ after)) :
    search cost (xs.filter keep) accept cap = search cost xs accept cap := by
  induction xs generalizing accept cap with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih accept cap le (fun y hy => drop y (List.mem_cons_of_mem _ hy))
    have best := search_best cost xs accept cap
    let bound := limit cost cap (search cost xs accept cap)
    have upper : bound ≤ cap := by
      cases e : search cost xs accept cap with
      | none => simp [bound,limit,e]
      | some ys => simpa [bound,limit,e] using Nat.le_of_lt (best.1 ys e).2.2
    cases hx : keep x with
    | true =>
      have take := ih (fun ys => accept (x :: ys)) (bound - cost x) (by omega)
        (fun y hy h p before => drop y (List.mem_cons_of_mem _ hy) h p (x :: before))
      rw [List.filter_cons_of_pos hx,search,search,tail]
      dsimp only
      rw [take]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx]),tail]
      have miss : search cost xs (fun ys => accept (x :: ys)) (bound - cost x) = none := by
        cases e : search cost xs (fun ys => accept (x :: ys)) (bound - cost x) with
        | none => rfl
        | some ys =>
          obtain ⟨sub,ok,lt⟩ := (search_best cost _ _ _).1 ys e
          have valid : accept ys := drop x (by simp) hx (by omega) [] ys ok
          have low : bound ≤ (ys.map cost).sum := best.2 ys sub valid
          omega
      rw [search]
      dsimp only
      rw [miss]
      split
      · subst cap
        cases xs <;> simp [search]
      · simp

/-- Filtering preserves the exact selection, including ties, if removing any
discarded entry within budget preserves acceptance in every context. -/
theorem cheapest_filter (xs : List A) (accept : List A → Bool) (budget : Nat)
    (keep : A → Bool) (drop : ∀ x ∈ xs, keep x = false → cost x ≤ budget →
      ∀ before after : List A, accept (before ++ x :: after) → accept (before ++ after)) :
    cheapest? cost (xs.filter keep) accept budget = cheapest? cost xs accept budget :=
  search_filter cost xs accept budget keep (budget + 1) (Nat.le_refl _) drop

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

-- A selected head must beat every feasible solution that skips it.
private theorem search_cons_cases {x : A} {xs ys : List A} {accept : List A → Bool} {cap : Nat}
    (hit : search cost (x :: xs) accept cap = some ys) :
    search cost xs accept cap = some ys ∨
      ∃ zs bound, search cost xs (fun tail => accept (x :: tail)) bound = some zs ∧
        ys = x :: zs ∧ ∀ other, other.Sublist xs → accept other →
          (ys.map cost).sum < (other.map cost).sum := by
  rw [search] at hit
  split at hit
  · contradiction
  dsimp only at hit
  split at hit
  · rename_i room
    split at hit
    · rename_i zs found
      cases hit
      refine Or.inr ⟨zs,_,found,rfl,?_⟩
      intro other sub ok
      have price := ((search_best cost _ _ _).1 zs found).2.2
      have lower := (search_best cost xs accept cap).2 other sub ok
      rw [List.map_cons,List.sum_cons]
      omega
    · exact Or.inl hit
  · exact Or.inl hit

/-- If the tail alone can achieve the selected cost, the search skips the
head and returns exactly the solution it would choose on the tail. -/
theorem cheapest_skip {x : A} {xs ys : List A} {accept : List A → Bool} {budget : Nat}
    (hit : cheapest? cost (x :: xs) accept budget = some ys)
    (other : List A) (sub : other.Sublist xs) (ok : accept other)
    (tie : (other.map cost).sum = (ys.map cost).sum) :
    cheapest? cost xs accept budget = some ys := by
  rcases search_cons_cases cost hit with skipped | ⟨_,_,_,_,strict⟩
  · exact skipped
  · exact (Nat.ne_of_lt (strict other sub ok) tie.symm).elim

private theorem search_unique {xs ys zs : List A} {accept : List A → Bool} {lo hi : Nat}
    (left : search cost xs accept lo = some ys) (right : search cost xs accept hi = some zs) :
    ys = zs := by
  induction xs generalizing ys zs accept lo hi with
  | nil =>
    have ly := (search_best cost _ _ _).1 ys left
    have rz := (search_best cost _ _ _).1 zs right
    simp at ly rz
    exact ly.1.trans rz.1.symm
  | cons x xs ih =>
    have l := (search_best cost (x :: xs) accept lo).1 ys left
    have r := (search_best cost (x :: xs) accept hi).1 zs right
    have minL := (search_best cost (x :: xs) accept lo).2 zs r.1 r.2.1
    have minR := (search_best cost (x :: xs) accept hi).2 ys l.1 l.2.1
    simp only [left,right,limit,Option.map_some,Option.getD_some] at minL minR
    have tie := Nat.le_antisymm minL minR
    rcases search_cons_cases cost left with a | ⟨u,_,a,rfl,strictL⟩ <;>
      rcases search_cons_cases cost right with b | ⟨v,_,b,rfl,strictR⟩
    · exact ih a b
    · have ok := (search_best cost _ _ _).1 _ a
      exact (Nat.ne_of_lt (strictR _ ok.1 ok.2.1) tie.symm).elim
    · have ok := (search_best cost _ _ _).1 _ b
      exact (Nat.ne_of_lt (strictL _ ok.1 ok.2.1) tie).elim
    · exact congrArg (x :: ·) (ih a b)

/-- Once a solution is known, changing the budget preserves the exact
selection if it still fits. A budget below its price admits no solution. -/
theorem cheapest_change_budget {xs ys : List A} {accept : List A → Bool} {budget : Nat}
    (hit : cheapest? cost xs accept budget = some ys) (next : Nat) :
    cheapest? cost xs accept next =
      if (ys.map cost).sum ≤ next then some ys else none := by
  have spec := cheapest_spec cost xs accept budget
  rw [hit] at spec
  have other := cheapest_spec cost xs accept next
  cases h : cheapest? cost xs accept next <;> rw [h] at other
  · exact (ite_eq_right (Nat.not_le_of_gt (other ys spec.1 spec.2.1))).symm
  · have eq := search_unique cost h hit
    subst ys
    exact (ite_eq_left other.2.2.1).symm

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

private abbrev constrained (enough fits : List A → Bool) : Tests A :=
  ⟨fun _ => true,fun rev xs => enough (rev.reverseAux xs),
    fun rev x => fits (rev.reverseAux [x])⟩

private theorem priced_between (xs rev : List A) (enough fits : List A → Bool) (cap : Nat) :
    solve cost (constrained enough fits) xs rev cap =
      (between cost xs (fun ys => enough (rev.reverseAux ys))
        (fun ys => fits (rev.reverseAux ys)) cap).map (charge cost) := by
  induction xs generalizing rev cap with
  | nil => cases cap <;> simp [solve,between,charge]
  | cons x xs ih =>
    rw [solve,between]
    simp only [ih,List.reverseAux_cons]
    split
    · rfl
    have skip (ok : Bool) (ys : Option (List A)) :
        (if ok then ys.map (charge cost) else none) =
        (if ok then ys else none).map (charge cost) := by split <;> rfl
    simp only [skip,charge_limit]
    generalize (if enough (rev.reverseAux xs) then between cost xs
      (fun ys => enough (rev.reverseAux ys)) (fun ys => fits (rev.reverseAux ys)) cap else none) = skipped
    split
    · rename_i zero
      simp [zero]
    split
    · exact charge_cons ..
    · rfl

private def betweenFast (xs : List A) (enough fits : List A → Bool) (cap : Nat) :=
  (execute cost (constrained enough fits) xs cap).map Prod.fst

@[csimp] private theorem between_fast : @between = @betweenFast := by
  funext A cost xs enough fits cap
  simp [betweenFast,execute_eq,priced_between,Function.comp_def,charge]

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
