namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

/-- Search from lo through hi. The upper bound must pass and every input
below lo must fail. The test must be upward closed. -/
def leastFrom (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if test mid then leastFrom lo mid else leastFrom (mid + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

theorem leastFrom_spec (check : ∀ n, test n ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) (lo hi : Nat)
    (upper : P hi) (lower : ∀ n, P n → lo ≤ n) :
    P (leastFrom test lo hi) ∧ ∀ n, P n → leastFrom test lo hi ≤ n := by
  rw [leastFrom]
  split
  · dsimp only
    split
    · rename_i hit
      exact leastFrom_spec check mono _ _ ((check _).mp hit) lower
    · rename_i miss
      apply leastFrom_spec check mono _ _ upper
      intro n ok
      apply Nat.succ_le_of_lt
      exact Nat.lt_of_not_ge fun h => miss ((check _).mpr (mono ok h))
  · rename_i ge
    exact ⟨upper,fun n ok => Nat.le_trans (Nat.le_of_not_lt ge) (lower n ok)⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Find the first passing value for an upward-closed test with a known passing upper bound. -/
def least (upper : Nat) := leastFrom test 0 upper

theorem least_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (upper : Nat) (ok : P upper) :
    P (least test upper) ∧ ∀ n, P n → least test upper ≤ n :=
  leastFrom_spec test P check mono 0 upper ok (fun _ _ => Nat.zero_le _)

/-- Check zero first, then search up to an inclusive limit. -/
def find? (limit : Nat) : Option Nat :=
  if test 0 then some 0
  else if limit = 0 then none
  else if test limit then some (leastFrom test 1 limit) else none

private theorem leastFrom_le (lo hi : Nat) :
    leastFrom test lo hi ≤ hi := by
  rw [leastFrom]
  split
  · dsimp only
    split
    · exact Nat.le_trans (leastFrom_le _ _) (by omega)
    · exact leastFrom_le _ _
  · exact Nat.le_refl _
termination_by hi - lo
decreasing_by all_goals omega

/-- Any reported input lies within the search limit, even for a nonmonotone test. -/
theorem find?_le {limit n : Nat} (hit : find? test limit = some n) : n ≤ limit := by
  unfold find? at hit
  split at hit
  · cases hit
    exact Nat.zero_le _
  split at hit
  · cases hit
  split at hit
  · cases hit
    exact leastFrom_le _ _ _
  · cases hit

theorem find_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (limit : Nat) :
    match find? test limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some n => P n ∧ n ≤ limit ∧ ∀ k, P k → n ≤ k := by
  unfold find?
  by_cases zero : test 0
  · rw [ite_eq_left zero]
    exact ⟨(check 0).mp (by assumption),Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right zero]
  by_cases empty : limit = 0
  · rw [ite_eq_left empty]
    intro n le ok
    have eq : n = 0 := by omega
    exact zero ((check 0).mpr (eq ▸ ok))
  rw [ite_eq_right empty]
  by_cases yes : test limit
  · rw [ite_eq_left yes]
    have top := (check limit).mp yes
    have result := leastFrom_spec test P check mono 1 limit top (by
      intro n ok
      cases n with
      | zero => exact (zero ((check _).mpr ok)).elim
      | succ => omega)
    exact ⟨result.1,result.2 limit top,result.2⟩
  · rw [ite_eq_right yes]
    exact fun n le ok => yes ((check _).mpr (mono ok le))

-- Avoid evaluating an expensive cap when a much smaller input already passes.
private def grow (cap n : Nat) : Nat :=
  if n < cap then
    if test n then n else grow cap (max 1 (2*n))
  else cap
termination_by cap - n
decreasing_by omega

private theorem grow_spec (cap n : Nat) :
    grow test cap n ≤ cap ∧ (grow test cap n = cap ∨ test (grow test cap n)) := by
  rw [grow]
  split
  · split
    · exact ⟨by omega,Or.inr (by assumption)⟩
    · exact grow_spec cap _
  · exact ⟨Nat.le_refl _,Or.inl rfl⟩
termination_by cap - n
decreasing_by omega

/-- Probe zero and successive powers of two below cap. Return the first passing
probe or cap. The cap itself need not pass. -/
def probeUpper (cap : Nat) := grow test cap 0

theorem probeUpper_spec (cap : Nat) :
    probeUpper test cap ≤ cap ∧ (probeUpper test cap = cap ∨ test (probeUpper test cap)) :=
  grow_spec test cap 0

/-- Search an upward-closed test at zero and powers of two before binary search.
Use this when evaluating the test gets more expensive as the input grows. -/
def findGrowing? (cap : Nat) : Option Nat :=
  let upper := probeUpper test cap
  if upper < cap then some (least test upper) else find? test cap

theorem findGrowing_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (cap : Nat) :
    match findGrowing? test cap with
    | none => ∀ n, n ≤ cap → ¬ P n
    | some n => P n ∧ n ≤ cap ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨le,bound⟩ := probeUpper_spec test cap
  unfold findGrowing?
  dsimp only
  by_cases lt : probeUpper test cap < cap
  · rw [ite_eq_left lt]
    have ok := (check _).mp (bound.resolve_left (Nat.ne_of_lt lt))
    have spec := least_spec test P check mono _ ok
    exact ⟨spec.1,Nat.le_trans (spec.2 _ ok) le,spec.2⟩
  · rw [ite_eq_right lt]
    exact find_spec test P check mono cap

/-- Greatest passing value up to an inclusive limit for a downward-closed test. -/
def greatest? (limit : Nat) : Option Nat :=
  (find? (fun n => test (limit - n)) limit).map (limit - ·)

theorem greatest_spec (check : ∀ n, test n ↔ P n)
    (down : ∀ {a b}, P b → a ≤ b → P a) (limit : Nat) :
    match greatest? test limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some n => P n ∧ n ≤ limit ∧ ∀ k, k ≤ limit → P k → k ≤ n := by
  have spec := find_spec (fun n => test (limit - n)) (fun n => P (limit - n))
    (fun _ => check _) (fun h le => down h (by omega)) limit
  unfold greatest?
  cases eq : find? (fun n => test (limit - n)) limit <;> rw [eq] at spec
  · intro n le pass
    exact spec (limit - n) (by omega) (by rwa [show limit - (limit - n) = n by omega])
  · obtain ⟨ok,_,first⟩ := spec
    refine ⟨ok,Nat.sub_le ..,?_⟩
    intro k le pass
    have := first (limit - k) (by rwa [show limit - (limit - k) = k by omega])
    dsimp only
    omega

end Gamelib.Threshold
