import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Optimization.Counts

namespace Gamelib.Assignment

variable {A : Type} (compatible : A → A → Bool)

-- A different first choice can change the final test even if it permits
-- exactly the same suffixes. Keep every compatible candidate in this search.
private def searchWhere : Nat → List (List A) → (List A → Bool) → Option (List A)
  | _, [], accept => if accept [] then some [] else none
  | 0, _ :: _, _ => none
  | fuel+1, row :: rest, accept =>
    row.findSome? fun x =>
      let next := rest.map (List.filter (compatible x))
      if next.any List.isEmpty then none
      else (searchWhere fuel next (fun xs => accept (x::xs))).map (x :: ·)

/-- Require a predicate on the whole assignment in addition to pairwise rules.
Try rows and their entries in input order. -/
def solveWhere (rows : List (List A)) (accept : List A → Bool) :=
  searchWhere compatible rows.length rows accept

theorem solveWhere_spec (rows : List (List A)) (accept : List A → Bool) :
    match solveWhere compatible rows accept with
    | some xs => Valid compatible rows xs ∧ accept xs
    | none => ∀ xs, Valid compatible rows xs → accept xs = false := by
  unfold solveWhere
  generalize len : rows.length = fuel
  induction fuel generalizing rows accept with
  | zero =>
    simp at len
    subst rows
    rw [searchWhere]
    cases h : accept [] with
    | true => simp [Valid,Picks,h]
    | false =>
      intro xs valid
      cases xs with
      | nil => exact h
      | cons => exact valid.1.elim
  | succ fuel ih =>
    cases rows with
    | nil => contradiction
    | cons row rest =>
      simp at len
      rw [searchWhere]
      split
      · rename_i hit
        obtain ⟨x,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
        dsimp only at eq
        split at eq
        · contradiction
        obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp eq
        have ok := ih (rest.map (List.filter (compatible x))) (fun ys => accept (x::ys))
          (by simp [len])
        rw [found] at ok
        exact ⟨(valid_cons ..).mpr ⟨mem,ok.1⟩,ok.2⟩
      · rename_i miss
        intro xs valid
        cases xs with
        | nil => exact valid.1.elim
        | cons x xs =>
          obtain ⟨mem,tail⟩ := (valid_cons ..).mp valid
          have no := List.findSome?_eq_none_iff.mp miss x mem
          simp [valid_nonempty compatible tail] at no
          have bad := ih (rest.map (List.filter (compatible x))) (fun ys => accept (x::ys))
            (by simp [len])
          rw [no] at bad
          exact bad xs tail

-- Discard a branch if all completions fall inside a forbidden interval.
private def exclusionsPossible (forbidden : List (CountRule A)) (rev : List A)
    (rows : List (List A)) :=
  forbidden.all fun r =>
    let n := rev.countP r.test
    n + rows.countP (fun row => row.all r.test) < r.count.first ||
      r.count.last < n + rows.countP (fun row => row.any r.test)

private theorem exclusions_of_valid {forbidden : List (CountRule A)} {rev xs : List A}
    {rows : List (List A)} (picks : Picks rows xs)
    (pass : forbidden.all fun r => !r.accepts (rev ++ xs)) :
    exclusionsPossible forbidden rev rows := by
  apply List.all_eq_true.mpr
  intro r mem
  have ok := List.all_eq_true.mp pass r mem
  have bounds := Picks.count_bounds r.test picks
  simp only [CountRule.accepts,Bool.not_eq_true',decide_eq_false_iff_not,Interval.contains,
    List.countP_append] at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

private def counted (rules forbidden : List (CountRule A)) (rev : List A) (accept : List A → Bool)
    (xs : List A) :=
  (rules.all fun r => r.accepts (rev ++ xs)) &&
    (forbidden.all fun r => !r.accepts (rev ++ xs)) && accept xs

private def searchCounted (rules forbidden : List (CountRule A)) :
    Nat → List (List A) → List A → (List A → Bool) → Option (List A)
  | 0, _, rev, accept => if counted rules forbidden rev accept [] then some [] else none
  | _+1, [], _, _ => none
  | fuel+1, row :: rest, rev, accept =>
    if countsPossible rules rev (row :: rest) && exclusionsPossible forbidden rev (row :: rest) then
      row.findSome? fun x =>
        let next := rest.map (List.filter (compatible x))
        if next.any List.isEmpty then none
        else (searchCounted rules forbidden fuel next (x::rev) (fun xs => accept (x::xs))).map (x :: ·)
    else none

private theorem searchCounted_eq (rules forbidden : List (CountRule A)) (fuel : Nat)
    (rows : List (List A)) (rev : List A) (accept : List A → Bool) (len : rows.length = fuel) :
    searchCounted compatible rules forbidden fuel rows rev accept =
      solveWhere compatible rows (counted rules forbidden rev accept) := by
  induction fuel generalizing rows rev accept with
  | zero => simp at len; subst rows; simp [solveWhere,searchCounted,searchWhere]
  | succ fuel ih =>
    cases rows with
    | nil => contradiction
    | cons row rest =>
      simp at len
      rw [searchCounted]
      split
      · unfold solveWhere
        rw [List.length_cons,len,searchWhere]
        congr 1
        funext x
        dsimp only
        split
        · rfl
        · rw [ih _ _ _ (by simp [len])]
          have eq : counted rules forbidden (x::rev) (fun xs => accept (x::xs)) =
              (fun xs => counted rules forbidden rev accept (x::xs)) := by
            funext xs
            simp [counted,CountRule.accepts,List.countP_append,List.countP_cons,
              Nat.add_assoc]
          rw [eq,solveWhere,List.length_map,len]
      · rename_i impossible
        have spec := solveWhere_spec compatible (row :: rest) (counted rules forbidden rev accept)
        cases hit : solveWhere compatible (row :: rest) (counted rules forbidden rev accept) with
        | none => rfl
        | some xs =>
          rw [hit] at spec
          obtain ⟨required,excluded⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp spec.2).1
          exact (impossible (Bool.and_eq_true_iff.mpr ⟨countsPossible_of_picks spec.1.1 required,
            exclusions_of_valid spec.1.1 excluded⟩)).elim

/-- Find the first compatible selection satisfying every required count
and avoiding every forbidden interval. Both endpoints are inclusive.
Check the final predicate on complete selections in input order. -/
def solveCountedExcept (rows : List (List A)) (required forbidden : List (CountRule A))
    (accept : List A → Bool := fun _ => true) :=
  searchCounted compatible required forbidden rows.length rows [] accept

theorem solveCountedExcept_eq (rows : List (List A)) (required forbidden : List (CountRule A))
    (accept : List A → Bool) :
    solveCountedExcept compatible rows required forbidden accept =
      solveWhere compatible rows (fun xs =>
        (required.all fun r => r.accepts xs) &&
        (forbidden.all fun r => !r.accepts xs) && accept xs) := by
  rw [solveCountedExcept,searchCounted_eq _ _ _ _ _ _ _ rfl]
  rfl

/-- Prune branches that cannot meet every count interval before checking the final predicate. -/
def solveCounted (rows : List (List A)) (rules : List (CountRule A))
    (accept : List A → Bool := fun _ => true) :=
  solveCountedExcept compatible rows rules [] accept

theorem solveCounted_eq (rows : List (List A)) (rules : List (CountRule A))
    (accept : List A → Bool) :
    solveCounted compatible rows rules accept =
      solveWhere compatible rows (fun xs => (rules.all fun r => r.accepts xs) && accept xs) := by
  simp [solveCounted,solveCountedExcept_eq]

end Gamelib.Assignment
