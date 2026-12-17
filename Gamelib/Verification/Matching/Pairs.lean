import Gamelib.Verification.Matching.Solve

namespace Gamelib

namespace Matching
variable (m : Matching)

variable (link : PairCheck)

private def extend (pre : List Nat) (x : Nat) : Bool :=
  pre.count x < m.maximum x && pre.zipIdx.all fun a => link a (x,pre.length)

private theorem extend_of_accepts {pre rest : List Nat} {x : Nat}
    (ok : m.acceptsPairs link (pre ++ x :: rest)) (lt : x < m.bounds.length) :
    m.extend link pre x := by
  have both := Bool.and_eq_true_iff.mp ok
  have pairs := of_decide_eq_true both.2
  rw [List.zipIdx_append,List.zipIdx_cons,Nat.zero_add] at pairs
  have high := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp both.1).2 x (List.mem_range.mpr lt))).2
  have cap := of_decide_eq_true high
  simp [List.count_append] at cap
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),List.all_eq_true.mpr fun a ha =>
    (List.pairwise_append.mp pairs).2.2 a ha _ (by simp)⟩

private def explore (pre : List Nat) : List (List Nat) → Option (List Nat)
  | [] => if m.acceptsPairs link pre then some pre else none
  | row :: rows => row.findSome? fun x =>
    if m.extend link pre x then explore (pre ++ [x]) rows else none

private theorem explore_sound (pre : List Nat) (rows : List (List Nat)) {xs : List Nat}
    (hit : m.explore link pre rows = some xs) : m.acceptsPairs link xs := by
  induction rows generalizing pre with
  | nil => rw [explore] at hit; split at hit <;> simp_all
  | cons row rows ih =>
    rw [explore] at hit
    obtain ⟨_,x,_,_,eq,_⟩ := List.findSome?_eq_some_iff.mp hit
    split at eq
    · exact ih _ eq
    · contradiction

private theorem explore_complete (pre rest : List Nat) (rows : List (List Nat))
    (valid : rows.all fun row => row.all (· < m.bounds.length))
    (eligibleRest : eligible rows rest) (ok : m.acceptsPairs link (pre ++ rest)) :
    m.explore link pre rows ≠ none := by
  induction rows generalizing pre rest with
  | nil =>
    cases rest with
    | nil => simp [explore,show m.acceptsPairs link pre = true by simpa using ok]
    | cons => contradiction
  | cons row rows ih =>
    cases rest with
    | nil => contradiction
    | cons x rest =>
      simp only [eligible,List.contains_iff_mem,Bool.and_eq_true] at eligibleRest
      simp only [List.all_cons,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
      have step := m.extend_of_accepts link ok (valid.1 x eligibleRest.1)
      intro fail
      rw [explore] at fail
      have next := List.findSome?_eq_none_iff.mp fail x eligibleRest.1
      rw [ite_eq_left step] at next
      exact ih (pre ++ [x]) rest (by simpa using valid.2) eligibleRest.2 (by simpa using ok) next

/-- Reuse a capacity assignment when possible. Otherwise try alternative owners,
rejecting a branch as soon as a pair check or maximum count fails. -/
def solvePairs : Option (List Nat) :=
  match m.solve with
  | .assigned xs => if m.acceptsPairs link xs then some xs else m.explore link [] m.choices
  | .shortage _ | .overload _ | .invalidInput => none
  | .invalidCertificate => m.explore link [] m.choices

private def checkedPairs : Option (List Nat) :=
  match m.solve with
  | .assigned xs =>
    if xs.zipIdx.Pairwise (fun a b => link a b) then some xs else m.explore link [] m.choices
  | .shortage _ | .overload _ | .invalidInput => none
  | .invalidCertificate => m.explore link [] m.choices

-- The count solver already checked the owners and their quotas.
@[csimp] private theorem solvePairs_fast : @solvePairs = @checkedPairs := by
  funext m link
  unfold solvePairs checkedPairs
  cases h : m.solve <;> try rfl
  simp [acceptsPairs,m.solve_sound h]

/-- Find owners with no pair constraints. Fall back to exhaustive search if
the count solver cannot certify its result. Invalid bin indices give none. -/
def solveCounts? : Option (List Nat) :=
  match m.solve with
  | .assigned xs => some xs
  | .invalidCertificate => m.explore (fun _ _ => true) [] m.choices
  | _ => none

theorem solveCounts_eq : m.solveCounts? = m.solvePairs (fun _ _ => true) := by
  unfold solveCounts? solvePairs
  cases h : m.solve <;> try rfl
  simp [acceptsPairs,m.solve_sound h,List.pairwise_iff_getElem]

theorem solvePairs_spec :
    match m.solvePairs link with
    | some xs => m.acceptsPairs link xs = true
    | none => ∀ xs, m.acceptsPairs link xs = false := by
  have fallback : match m.explore link [] m.choices with
      | some xs => m.acceptsPairs link xs = true
      | none => ∀ xs, m.acceptsPairs link xs = false := by
    cases h : m.explore link [] m.choices with
    | some xs => exact m.explore_sound link _ _ h
    | none =>
      intro xs
      apply Bool.eq_false_iff.mpr
      intro ok
      have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
      exact m.explore_complete link [] xs _ good.1 good.2 ok h
  unfold solvePairs
  cases h : m.solve with
  | assigned xs =>
    by_cases ok : m.acceptsPairs link xs
    · simp [ok]
    · simpa only [ite_eq_right ok] using fallback
  | shortage bs => exact fun xs => by simp [acceptsPairs,m.solve_impossible (.inl h) xs]
  | overload bs => exact fun xs => by simp [acceptsPairs,m.solve_impossible (.inr h) xs]
  | invalidInput =>
    have invalid := m.solve_spec
    rw [h,ResultSpec] at invalid
    exact fun xs => by simp [acceptsPairs,accepts,invalid]
  | invalidCertificate => exact fallback

theorem solvePairs_iff :
    (m.solvePairs link).isSome ↔ ∃ owners, m.acceptsPairs link owners := by
  have spec := m.solvePairs_spec link
  cases h : m.solvePairs link <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨xs,ok⟩ => by simp [spec] at ok)
  · exact iff_of_true rfl ⟨_,spec⟩

theorem solveCounts_spec :
    match m.solveCounts? with
    | some xs => m.accepts xs = true
    | none => ∀ xs, m.accepts xs = false := by
  rw [solveCounts_eq]
  simpa [acceptsPairs,List.pairwise_iff_getElem] using m.solvePairs_spec (fun _ _ => true)

theorem solveCounts_iff : m.solveCounts?.isSome ↔ ∃ owners, m.accepts owners := by
  rw [solveCounts_eq,solvePairs_iff]
  simp [acceptsPairs,List.pairwise_iff_getElem]

end Matching
end Gamelib
