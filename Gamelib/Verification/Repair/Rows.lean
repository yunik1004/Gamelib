import Gamelib.Core.Foundation.Sum
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Repair.Preferences

/-! Keep required row restrictions and minimize the cost of unmet requests. -/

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
  Preference.missed (fun r => (rule r).accepted) prefs xs

def penalty (prefs : List R) (xs : List A) :=
  ((unmet rule prefs xs).map cost).sum

private def penaltyTR (prefs : List R) (xs : List A) :=
  sumBy cost (unmet rule prefs xs)

@[csimp] private theorem penalty_fast : @penalty = @penaltyTR := rfl

private theorem penalty_cons (r : R) (rest : List R) (xs : List A) :
    penalty rule cost (r :: rest) xs =
      if (rule r).accepted xs then penalty rule cost rest xs
      else cost r + penalty rule cost rest xs :=
  Preference.penalty_cons (fun s => (rule s).accepted) cost r rest xs

theorem penalty_le (prefs : List R) (xs : List A) :
    penalty rule cost prefs xs ≤ (prefs.map cost).sum :=
  Preference.penalty_le (fun r => (rule r).accepted) cost prefs xs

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

-- Record pending alternatives explicitly so long preference lists do not
-- consume one call frame for every decision.
private abbrev Choice (A : Type) := Option (List A × Nat)

private inductive Work (A R : Type) where
  | visit (rs : List (List A)) (cap : Nat) (prefs : List R)
  | relax (rs : List (List A)) (cap : Nat) (r : R) (rest : List R)
  | finish (extra : Nat) (keep : Choice A)

-- This bound counts both subtrees even when a branch is pruned. It is used
-- only in the termination proof.
private def weight : List R → Nat
  | [] => 1
  | _ :: rest => 2 * weight rest + 3

private def pending : List (Work A R) → Nat
  | [] => 0
  | .visit _ _ ps :: ws => weight ps + pending ws
  | .relax _ _ _ ps :: ws => weight ps + 2 + pending ws
  | .finish .. :: ws => 1 + pending ws

private def runSearch (req : List (Restriction A)) (result : Choice A)
    (work : List (Work A R)) : Choice A :=
  match work with
  | [] => result
  | .visit rs cap [] :: ws =>
    runSearch req (if cap = 0 then none else (solveWith compatible id rs req).map (·,0)) ws
  | .visit rs cap (r :: rest) :: ws =>
    if cap = 0 then runSearch req none ws
    else if (solveWith compatible id rs req).isSome then
      runSearch req none (.visit (restrict rs (rule r)) cap rest :: .relax rs cap r rest :: ws)
    else runSearch req none ws
  | .relax rs cap r rest :: ws =>
    let limit := bound cap result - cost r
    runSearch req none (.visit (restrict rs (rule r).negate) limit rest ::
      .finish (cost r) result :: ws)
  | .finish extra keep :: ws => runSearch req (prefer extra keep result) ws
termination_by pending work
decreasing_by all_goals simp only [pending,weight]; omega

private def interpret (req : List (Restriction A)) (result : Choice A) :
    Work A R → Choice A
  | .visit rs cap ps => optimize compatible rule cost req rs cap ps
  | .relax rs cap r rest =>
    prefer (cost r) result (optimize compatible rule cost req
      (restrict rs (rule r).negate) (bound cap result - cost r) rest)
  | .finish extra keep => prefer extra keep result

private theorem runSearch_eq (req : List (Restriction A)) (result : Choice A)
    (work : List (Work A R)) :
    runSearch compatible rule cost req result work =
      work.foldl (interpret compatible rule cost req) result := by
  fun_induction runSearch <;> simp_all [interpret,optimize] <;> rfl

private def optimizeTR (req : List (Restriction A)) (rs : List (List A)) (cap : Nat)
    (ps : List R) : Choice A :=
  runSearch compatible rule cost req none [.visit rs cap ps]

@[csimp] private theorem optimize_fast : @optimize = @optimizeTR := by
  funext A R compatible rule cost req rs cap ps
  rw [optimizeTR,runSearch_eq]
  rfl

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
        exact ⟨solveWith_valid compatible id found,by simp [penalty,unmet,Preference.missed],by omega⟩
      · intro ys valid
        obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp
          ((solveWith_iff compatible id rows req).mpr ⟨ys,valid⟩)
        simp [bound,hit,penalty,unmet,Preference.missed]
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
      match optimize compatible rule cost (required.map rule) rows (sumBy cost prefs + 1) prefs with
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
  simp only [sumBy_eq]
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
