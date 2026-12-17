/-! Scan consecutive natural numbers without allocating a list of candidates. -/

namespace Gamelib.NatRange

/-- Try at most `count` values starting at `start`, including `start` when
the count is positive. Return the first successful result. -/
def findSome? {A : Type} (f : Nat → Option A) (start : Nat) (count : Nat) : Option A :=
  match count with
  | 0 => none
  | n + 1 => match f start with
    | some a => some a
    | none => findSome? f (start + 1) n

theorem findSome_eq {A : Type} (f : Nat → Option A) (start count : Nat) :
    findSome? f start count = (List.range' start count).findSome? f := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [findSome?,List.range'_succ,List.findSome?_cons,ih]
    cases f start <;> rfl

/-- Return the least passing value in the half-open range. The test may
alternate between success and failure. -/
def find? (test : Nat → Bool) (start count : Nat) : Option Nat :=
  findSome? (fun n => if test n then some n else none) start count

theorem find_eq (test : Nat → Bool) (start count : Nat) :
    find? test start count = (List.range' start count).find? test := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    unfold find? at *
    rw [findSome?,List.range'_succ,List.find?_cons]
    cases test start <;> simp [ih]

theorem find_zero_eq (test : Nat → Bool) (count : Nat) :
    find? test 0 count = (List.range count).find? test := by
  rw [find_eq,List.range_eq_range']

/-- A test that stabilizes at a known bound has a global minimum success
exactly when the scan through that bound succeeds. -/
theorem find_stable (test : Nat → Bool) (bound : Nat)
    (stable : ∀ k, bound ≤ k → test bound = test k) :
    match find? test 0 (bound + 1) with
    | none => ∀ k, ¬ test k
    | some n => test n ∧ ∀ k, test k → n ≤ k := by
  rw [find_zero_eq]
  cases h : (List.range (bound + 1)).find? test with
  | none =>
    intro k ok
    have miss := List.find?_eq_none.mp h (min k bound) (List.mem_range.mpr (by omega))
    apply miss
    by_cases small : k ≤ bound
    · rwa [Nat.min_eq_left small]
    rwa [Nat.min_eq_right (by omega),stable k (by omega)]
  | some n =>
    obtain ⟨hit,_,earlier⟩ := List.find?_range_eq_some.mp h
    exact ⟨hit,fun k ok => Nat.le_of_not_gt fun lt => by
      simpa [ok] using earlier k lt⟩

/-- Search the same half-open range from its last value down to its first. -/
def findRev? (test : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if test (start + n) then some (start + n) else findRev? test start n

theorem findRev_eq (test : Nat → Bool) (start count : Nat) :
    findRev? test start count = (List.range' start count).findRev? test := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [findRev?,ih,List.range'_concat]
    cases h : test (start + n) <;>
      simp [List.findRev?_eq_find?_reverse,h]

theorem findRev_eq_max (test : Nat → Bool) (start count : Nat) :
    findRev? test start count = ((List.range' start count).filter test).max? := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [findRev?,List.range'_concat,Nat.one_mul]
    split
    · rename_i hit
      symm
      apply List.max?_eq_some_iff.mpr
      refine ⟨by simp [hit],?_⟩
      intro b mem
      have h := (List.mem_filter.mp mem).1
      rcases List.mem_append.mp h with earlier | last
      · obtain ⟨i,lt,rfl⟩ := List.mem_range'.mp earlier
        simp; omega
      exact Nat.le_of_eq (List.mem_singleton.mp last)
    · rename_i miss
      simp [miss,ih]

/-- Stop at the first failing value. An empty range passes. -/
def all (test : Nat → Bool) (start count : Nat) : Bool :=
  match count with
  | 0 => true
  | n + 1 => test start && all test (start + 1) n

theorem all_eq (test : Nat → Bool) (start count : Nat) :
    all test start count = (List.range' start count).all test := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih => rw [all,List.range'_succ,List.all_cons,ih]

private def scanCost (cost : Nat → Option Nat) (i : Nat) (best : Option (Nat × Nat)) :
    Nat → Option Nat
  | 0 => best.map Prod.fst
  | n + 1 =>
    match cost i with
    | none => scanCost cost (i+1) best n
    | some 0 => some i
    | some c =>
      let next := if best.any (fun b => b.2 ≤ c) then best else some (i,c)
      scanCost cost (i+1) next n

/-- Return the first index of minimum cost among `count` candidates starting at
`start`. Skip missing costs and stop as soon as a candidate costs zero. -/
def minCost? (cost : Nat → Option Nat) (start count : Nat) : Option Nat :=
  scanCost cost start none count

private def bestSoFar (cost : Nat → Option Nat) (start i : Nat) :
    Option (Nat × Nat) → Prop
  | none => ∀ k, start ≤ k → k < i → cost k = none
  | some (n,c) => start ≤ n ∧ n < i ∧ cost n = some c ∧ 0 < c ∧
      ∀ k, start ≤ k → k < i → ∀ d, cost k = some d → c ≤ d ∧ (c = d → n ≤ k)

private theorem scanCost_spec (cost : Nat → Option Nat) (start i : Nat)
    (best : Option (Nat × Nat)) (count : Nat) (le : start ≤ i)
    (ok : bestSoFar cost start i best) :
    match scanCost cost i best count with
    | none => ∀ k, start ≤ k → k < i + count → cost k = none
    | some n => start ≤ n ∧ n < i + count ∧ ∃ c, cost n = some c ∧
        ∀ k, start ≤ k → k < i + count → ∀ d, cost k = some d → c ≤ d ∧ (c = d → n ≤ k) := by
  induction count generalizing i best with
  | zero =>
    cases best with
    | none => exact ok
    | some b =>
      obtain ⟨n,c⟩ := b
      obtain ⟨lo,hi,hit,_,bound⟩ := ok
      exact ⟨lo,hi,c,hit,bound⟩
  | succ count ih =>
    rw [scanCost,show i + (count+1) = i+1 + count by omega]
    cases h : cost i with
    | none =>
      apply ih _ _ (by omega)
      cases best <;> simp only [bestSoFar] at * <;> grind
    | some c =>
      cases c with
      | zero =>
        refine ⟨le,by omega,0,h,?_⟩
        cases best <;> simp only [bestSoFar] at ok <;> grind
      | succ c =>
        apply ih _ _ (by omega)
        cases best with
        | none =>
          simp [bestSoFar] at ok ⊢
          grind
        | some b =>
          obtain ⟨n,d⟩ := b
          by_cases better : d ≤ c+1 <;> simp [bestSoFar,better] at ok ⊢ <;> grind

theorem minCost_spec (cost : Nat → Option Nat) (start count : Nat) :
    match minCost? cost start count with
    | none => ∀ k, start ≤ k → k < start + count → cost k = none
    | some n => start ≤ n ∧ n < start + count ∧ ∃ c, cost n = some c ∧
        ∀ k, start ≤ k → k < start + count → ∀ d, cost k = some d → c ≤ d ∧ (c = d → n ≤ k) :=
  scanCost_spec cost start start none count (Nat.le_refl _) (by simp [bestSoFar]; omega)

end Gamelib.NatRange
