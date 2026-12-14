import Gamelib.Verification.Assignment

namespace Gamelib.Assignment

variable {A R : Type} (compatible : A → A → Bool) (rule : R → Restriction A)
  (cost : R → Nat) (rows : List (List A))

def Restriction.accepted (r : Restriction A) (xs : List A) : Bool :=
  xs[r.row]?.any r.accepts

theorem Restriction.accepted_iff (r : Restriction A) (xs : List A) :
    r.accepted xs ↔ r.Holds xs := by
  unfold Restriction.accepted Restriction.Holds
  cases xs[r.row]? <;> simp

/-- Report each unmet preference in input order, including repeated occurrences. -/
def unmet (prefs : List R) (xs : List A) :=
  prefs.filter fun r => !(rule r).accepted xs

def penalty (prefs : List R) (xs : List A) :=
  ((unmet rule prefs xs).map cost).sum

private theorem penalty_cons (r : R) (rest : List R) (xs : List A) :
    penalty rule cost (r :: rest) xs =
      if (rule r).accepted xs then penalty rule cost rest xs
      else cost r + penalty rule cost rest xs := by
  cases h : (rule r).accepted xs <;> simp [penalty,unmet,h]

theorem penalty_le (prefs : List R) (xs : List A) :
    penalty rule cost prefs xs ≤ (prefs.map cost).sum := by
  induction prefs with
  | nil => simp [penalty,unmet]
  | cons r rest ih =>
    rw [penalty_cons,List.map_cons,List.sum_cons]
    split <;> omega

private def bound (cap : Nat) (result : Option (List A × Nat)) :=
  (result.map Prod.snd).getD cap

private def prefer (extra : Nat) (keep relax : Option (List A × Nat)) :=
  match relax with
  | some (xs,total) => some (xs, extra + total)
  | none => keep

private def Restriction.negate (r : Restriction A) : Restriction A :=
  ⟨r.row,fun x => !r.accepts x⟩

private theorem valid_map (req : List R) (xs : List A) :
    ValidWith compatible id rows (req.map rule) xs ↔ ValidWith compatible rule rows req xs := by
  simp [ValidWith]

-- A successful branch returns its exact cost. On failure, no solution costs less than cap.
private def Optimal (req : List (Restriction A)) (prefs : List R) (cap : Nat)
    (result : Option (List A × Nat)) : Prop :=
  (∀ xs total, result = some (xs,total) →
    ValidWith compatible id rows req xs ∧ total = penalty rule cost prefs xs ∧ total < cap) ∧
  ∀ ys, ValidWith compatible id rows req ys →
    bound cap result ≤ penalty rule cost prefs ys

private def restrict (rs : List (List A)) (r : Restriction A) :=
  rs.modify r.row (List.filter r.accepts)

private theorem optimal_restrict (req : List (Restriction A)) (r : Restriction A)
    (prefs : List R) (cap : Nat) (result : Option (List A × Nat)) (lt : r.row < rows.length) :
    Optimal compatible rule cost (restrict rows r) req prefs cap result →
      Optimal compatible rule cost rows (r :: req) prefs cap result := by
  simp only [Optimal,validWith_cons compatible id rows r req _ lt,restrict,id]
  exact fun h => h

-- Partition one row so the branches share no complete assignment.
private def optimize (req : List (Restriction A)) (rs : List (List A)) (cap : Nat) :
    List R → Option (List A × Nat)
  | [] => if cap = 0 then none else (solveWith compatible id rs req).map (·,0)
  | r :: rest =>
    if cap = 0 then none
    else if (solveWith compatible id rs req).isSome then
      let keep := optimize req (restrict rs (rule r)) cap rest
      let limit := bound cap keep
      let relax := optimize req (restrict rs (rule r).negate) (limit - cost r) rest
      prefer (cost r) keep relax
    else none

private theorem combine (req : List (Restriction A)) (rest : List R) (r : R) (cap : Nat)
    (index : (rule r).row < rows.length)
    (keep relax : Option (List A × Nat))
    (hk : Optimal compatible rule cost rows (rule r :: req) rest cap keep)
    (hr : Optimal compatible rule cost rows ((rule r).negate :: req) rest
      (bound cap keep - cost r) relax) :
    Optimal compatible rule cost rows req (r :: rest) cap (prefer (cost r) keep relax) := by
  let limit := bound cap keep
  have le : limit ≤ cap := by
    cases h : keep with
    | none => simp [limit,bound,h]
    | some pair =>
      obtain ⟨xs,total⟩ := pair
      simpa [limit,bound,h] using Nat.le_of_lt (hk.1 xs total h).2.2
  have lower (ys) (ok : ValidWith compatible id rows req ys)
      (sat : (rule r).accepted ys) : limit ≤ penalty rule cost rest ys :=
    hk.2 ys ⟨ok.1,by simp only [List.forall_mem_cons]
                     exact ⟨(Restriction.accepted_iff ..).mp sat,ok.2⟩⟩
  have rejected (ys) (valid : ValidWith compatible id rows req ys)
      (miss : ¬ (rule r).accepted ys) :
      ValidWith compatible id rows ((rule r).negate :: req) ys := by
    have lt : (rule r).row < ys.length := by rwa [valid.1.1.length_eq]
    refine ⟨valid.1, List.forall_mem_cons.mpr ⟨?_,valid.2⟩⟩
    simp [Restriction.accepted,List.getElem?_eq_getElem lt] at miss
    exact ⟨_,List.getElem?_eq_getElem lt,by simp [Restriction.negate,miss]⟩
  cases h : relax with
  | some pair =>
    obtain ⟨xs,total⟩ := pair
    obtain ⟨⟨valid,all⟩,score,lt⟩ := hr.1 xs total h
    obtain ⟨neg,required⟩ := List.forall_mem_cons.mp all
    obtain ⟨x,atRow,no⟩ := neg
    have miss : (rule r).accepted xs = false := by
      simp [Restriction.negate] at atRow no
      simp [Restriction.accepted,atRow,no]
    change total < limit - cost r at lt
    have cheap : cost r + total < limit := by omega
    constructor
    · intro ys n hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨⟨valid,required⟩,by simp [penalty_cons,miss,score],Nat.lt_of_lt_of_le cheap le⟩
    · intro ys ok
      change cost r + total ≤ _
      rw [penalty_cons]
      split
      · exact Nat.le_trans (Nat.le_of_lt cheap) (lower ys ok ‹_›)
      · have cmp := hr.2 ys (rejected ys ok ‹_›)
        rw [h] at cmp
        exact Nat.add_le_add_left cmp _
  | none =>
    constructor
    · intro xs n hit
      obtain ⟨⟨valid,all⟩,score,lt⟩ := hk.1 xs n hit
      obtain ⟨sat,required⟩ := List.forall_mem_cons.mp all
      have yes := (Restriction.accepted_iff (rule r) xs).mpr sat
      exact ⟨⟨valid,required⟩,by simp [penalty_cons,yes,score],lt⟩
    · intro ys valid
      change limit ≤ _
      rw [penalty_cons]
      split
      · exact lower ys valid ‹_›
      · have cmp := hr.2 ys (rejected ys valid ‹_›)
        rw [h] at cmp
        change limit - cost r ≤ _ at cmp
        omega

private theorem optimize_spec (req : List (Restriction A)) (prefs : List R) (cap : Nat)
    (indices : ∀ r ∈ prefs, (rule r).row < rows.length) :
    Optimal compatible rule cost rows req prefs cap
      (optimize compatible rule cost req rows cap prefs) := by
  induction prefs generalizing rows cap with
  | nil =>
    rw [optimize]
    split
    · subst cap
      simp [Optimal,bound]
    · rename_i pos
      constructor
      · intro xs n hit
        obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨solveWith_valid compatible id found,by simp [penalty,unmet],by omega⟩
      · intro ys valid
        obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp
          ((solveWith_iff compatible id rows req).mpr ⟨ys,valid⟩)
        simp [bound,hit,penalty,unmet]
  | cons r rest ih =>
    rw [optimize]
    split
    · subst cap
      simp [Optimal,bound]
    · split
      · rw [List.forall_mem_cons] at indices
        exact combine compatible rule cost rows req rest r cap indices.1 _ _
          (optimal_restrict compatible rule cost rows req _ rest _ _ indices.1
            (ih _ _ (by simpa [restrict] using indices.2)))
          (optimal_restrict compatible rule cost rows req _ rest _ _ indices.1
            (ih _ _ (by simpa [restrict] using indices.2)))
      · rename_i fail
        rw [solveWith_iff] at fail
        exact ⟨by simp,fun ys valid => (fail ⟨ys,valid⟩).elim⟩

inductive RepairResult (A R : Type) where
  | assigned (xs : List A) (unmet : List R) (penalty : Nat)
  | invalidRow (request : R)
  | impossible
  deriving Repr, DecidableEq

/-- Minimize the total cost of unmet preferences while enforcing every required
request. Check all indices before considering any relaxation. -/
def repair (required prefs : List R) : RepairResult A R :=
  match (required ++ prefs).find? (fun r => rows.length ≤ (rule r).row) with
  | some r => .invalidRow r
  | none =>
    match solveWith compatible rule rows (required ++ prefs) with
    | some xs => .assigned xs [] 0
    | none =>
      match optimize compatible rule cost (required.map rule) rows ((prefs.map cost).sum + 1) prefs with
      | none => .impossible
      | some (xs,total) => .assigned xs (unmet rule prefs xs) total

def RepairSpec (required prefs : List R) : RepairResult A R → Prop
  | .invalidRow r => r ∈ required ++ prefs ∧ rows.length ≤ (rule r).row
  | .impossible => ∀ xs, ¬ ValidWith compatible rule rows required xs
  | .assigned xs misses total =>
    ValidWith compatible rule rows required xs ∧
    misses = unmet rule prefs xs ∧ total = penalty rule cost prefs xs ∧
    ∀ ys, ValidWith compatible rule rows required ys → total ≤ penalty rule cost prefs ys

theorem repair_sound (required prefs : List R) :
    RepairSpec compatible rule cost rows required prefs
      (repair compatible rule cost rows required prefs) := by
  unfold repair
  split
  · rename_i hit
    have bad := List.find?_some hit
    exact ⟨List.mem_of_find?_eq_some hit,of_decide_eq_true bad⟩
  · split
    · rename_i xs hit
      obtain ⟨valid,all⟩ := solveWith_valid compatible rule hit
      have empty : unmet rule prefs xs = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r mem
        simp [Restriction.accepted_iff,all r (List.mem_append_right _ mem)]
      exact ⟨⟨valid,fun r m => all r (List.mem_append_left _ m)⟩,empty.symm,
        by simp [penalty,empty],fun _ _ => Nat.zero_le _⟩
    · rename_i _ indices _ _
      have inRange (r) (m : r ∈ prefs) : (rule r).row < rows.length := by
        have h := List.find?_eq_none.mp indices r (List.mem_append_right required m)
        simpa using h
      have spec := optimize_spec compatible rule cost rows (required.map rule) prefs
        ((prefs.map cost).sum + 1) inRange
      split
      · rename_i miss
        intro xs ok
        have high := spec.2 xs ((valid_map ..).mpr ok)
        rw [miss] at high
        change (prefs.map cost).sum + 1 ≤ penalty rule cost prefs xs at high
        have low := penalty_le rule cost prefs xs
        omega
      · rename_i xs total hit
        obtain ⟨ok,score,_⟩ := spec.1 xs total hit
        refine ⟨(valid_map ..).mp ok,rfl,score,fun ys valid => ?_⟩
        simpa [bound,hit] using spec.2 ys ((valid_map ..).mpr valid)

/-- Search with an inclusive budget. Return a minimum-cost witness and its cost.
An invalid index, an infeasible design or an insufficient budget gives none. -/
def repairWithin (required prefs : List R) (budget : Nat) : Option (List A × Nat) :=
  if (required ++ prefs).all (fun r => (rule r).row < rows.length) then
    optimize compatible rule cost (required.map rule) rows (budget + 1) prefs
  else none

def WithinBudget (required prefs : List R) (budget : Nat) (xs : List A) :=
  (∀ r ∈ required ++ prefs, (rule r).row < rows.length) ∧
  ValidWith compatible rule rows required xs ∧ penalty rule cost prefs xs ≤ budget

theorem repairWithin_valid {required prefs : List R} {budget total : Nat} {xs : List A}
    (hit : repairWithin compatible rule cost rows required prefs budget = some (xs,total)) :
    WithinBudget compatible rule cost rows required prefs budget xs ∧
    total = penalty rule cost prefs xs ∧
    ∀ ys, ValidWith compatible rule rows required ys → total ≤ penalty rule cost prefs ys := by
  unfold repairWithin at hit
  split at hit
  · rename_i check
    simp only [List.all_eq_true,decide_eq_true_eq] at check
    have spec := optimize_spec compatible rule cost rows (required.map rule) prefs (budget + 1)
      (fun r m => check r (List.mem_append_right _ m))
    obtain ⟨ok,score,lt⟩ := spec.1 xs total hit
    refine ⟨⟨check,(valid_map ..).mp ok,by omega⟩,score,fun ys valid => ?_⟩
    simpa [bound,hit] using spec.2 ys ((valid_map ..).mpr valid)
  · contradiction

theorem repairWithin_iff (required prefs : List R) (budget : Nat) :
    (repairWithin compatible rule cost rows required prefs budget).isSome ↔
      ∃ xs, WithinBudget compatible rule cost rows required prefs budget xs := by
  constructor
  · intro h
    obtain ⟨⟨xs,total⟩,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨xs,(repairWithin_valid compatible rule cost rows hit).1⟩
  · rintro ⟨xs,check,ok,le⟩
    unfold repairWithin
    simp only [List.all_eq_true,decide_eq_true_eq]
    split
    case isFalse no => exact (no check).elim
    have spec := optimize_spec compatible rule cost rows (required.map rule) prefs (budget + 1)
      (fun r m => check r (List.mem_append_right _ m))
    have lower := spec.2 xs ((valid_map ..).mpr ok)
    cases h : optimize compatible rule cost (required.map rule) rows (budget + 1) prefs with
    | some => rfl
    | none =>
      rw [h] at lower
      change budget + 1 ≤ penalty rule cost prefs xs at lower
      omega

end Gamelib.Assignment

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

private theorem penalty_cons (r : R) (rest : List R) (x : A) :
    penalty holds cost (r :: rest) x =
      if holds r x then penalty holds cost rest x else cost r + penalty holds cost rest x := by
  cases h : holds r x <;> simp [penalty,missed,h]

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
      let fixed := (parts.2.map cost).sum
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

namespace Gamelib.Assignment

variable {A R : Type} (compatible : A → A → Bool) (rows : List (List A))
  (rule : R → CountRule A) (cost : R → Nat)

private theorem countSolver_spec (accept : List A → Bool) :
    Preference.SolverSpec (fun rs => solveCounted compatible rows (rs.map rule) accept)
      (fun r xs => (rule r).accepts xs) (fun xs => Valid compatible rows xs ∧ accept xs) := by
  intro rs
  dsimp only
  rw [solveCounted_eq]
  have spec := solveWhere_spec compatible rows
    (fun xs => ((rs.map rule).all fun r => r.accepts xs) && accept xs)
  cases h : solveWhere compatible rows
      (fun xs => ((rs.map rule).all fun r => r.accepts xs) && accept xs) <;> rw [h] at spec
  · rintro xs ⟨⟨valid,pass⟩,counts⟩
    have all : (rs.map rule).all fun r => r.accepts xs := by simpa using counts
    simpa [pass,all] using spec xs valid
  · obtain ⟨valid,ok⟩ := spec
    obtain ⟨counts,pass⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨valid,pass⟩,by simpa using counts⟩

/-- Enforce required counts and the final check. Charge each missed preference
once per occurrence, regardless of the size of the count discrepancy. -/
def repairCounts (required prefs : List R) (accept : List A → Bool := fun _ => true) :
    Option (List A × List R × Nat) :=
  let solve := fun rs : List R => solveCounted compatible rows (rs.map rule) accept
  (Preference.minimize solve cost required prefs).map fun (xs,total) =>
    (xs,Preference.missed (fun r ys => (rule r).accepts ys) prefs xs,total)

theorem repairCounts_spec (required prefs : List R) (accept : List A → Bool) :
    let valid := fun xs => (Valid compatible rows xs ∧ accept xs) ∧
      ∀ r ∈ required, (rule r).accepts xs
    let missed := Preference.missed (fun r xs => (rule r).accepts xs) prefs
    match repairCounts compatible rows rule cost required prefs accept with
    | none => ∀ xs, ¬ valid xs
    | some (xs,unmet,total) =>
      valid xs ∧ unmet = missed xs ∧ total = (unmet.map cost).sum ∧
        ∀ ys, valid ys → total ≤ ((missed ys).map cost).sum := by
  let solve := fun rs : List R => solveCounted compatible rows (rs.map rule) accept
  have spec := Preference.minimize_spec _ _ cost _
    (countSolver_spec compatible rows rule accept) required prefs
  unfold repairCounts
  dsimp only
  generalize h : Preference.minimize solve cost required prefs = result
  rw [show Preference.minimize _ cost required prefs = result from h] at spec
  cases result with
  | none => exact spec
  | some pair =>
    obtain ⟨xs,total⟩ := pair
    exact ⟨spec.1,rfl,spec.2⟩

end Gamelib.Assignment
