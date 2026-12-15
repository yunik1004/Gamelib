namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

private def narrow (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if test mid then narrow lo mid else narrow (mid + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

private theorem narrow_spec (check : ∀ n, test n ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) (lo hi : Nat)
    (upper : P hi) (lower : ∀ n, P n → lo ≤ n) :
    P (narrow test lo hi) ∧ ∀ n, P n → narrow test lo hi ≤ n := by
  rw [narrow]
  split
  · dsimp only
    split
    · rename_i hit
      exact narrow_spec check mono _ _ ((check _).mp hit) lower
    · rename_i miss
      apply narrow_spec check mono _ _ upper
      intro n ok
      apply Nat.succ_le_of_lt
      exact Nat.lt_of_not_ge fun h => miss ((check _).mpr (mono ok h))
  · rename_i ge
    exact ⟨upper,fun n ok => Nat.le_trans (Nat.le_of_not_lt ge) (lower n ok)⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Find the first passing value for an upward-closed test with a known passing upper bound. -/
def least (upper : Nat) := narrow test 0 upper

theorem least_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (upper : Nat) (ok : P upper) :
    P (least test upper) ∧ ∀ n, P n → least test upper ≤ n :=
  narrow_spec test P check mono 0 upper ok (fun _ _ => Nat.zero_le _)

/-- Check zero first, then search up to an inclusive limit. -/
def find? (limit : Nat) : Option Nat :=
  if test 0 then some 0
  else if limit = 0 then none
  else if test limit then some (narrow test 1 limit) else none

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
    have result := narrow_spec test P check mono 1 limit top (by
      intro n ok
      cases n with
      | zero => exact (zero ((check _).mpr ok)).elim
      | succ => omega)
    exact ⟨result.1,result.2 limit top,result.2⟩
  · rw [ite_eq_right yes]
    exact fun n le ok => yes ((check _).mpr (mono ok le))

section Witness
variable {α : Type u} (run : Nat → Option α)

private def narrowWith (lo hi : Nat) (best : α) : Nat × α :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match run mid with
    | none => narrowWith (mid + 1) hi best
    | some x => narrowWith lo mid x
  else (hi,best)
termination_by hi - lo
decreasing_by all_goals omega

private theorem narrowWith_eq (lo hi : Nat) (best : α) (hit : run hi = some best) :
    let n := narrow (fun k => (run k).isSome) lo hi
    some (narrowWith run lo hi best) = (run n).map (Prod.mk n) := by
  dsimp only
  rw [narrowWith,narrow]
  by_cases h : lo < hi
  · simp only [ite_eq_left h]
    cases mid : run ((lo + hi) / 2) with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      exact narrowWith_eq _ _ _ hit
    | some x =>
      simp only [Option.isSome_some,ite_true]
      exact narrowWith_eq _ _ _ mid
  · simp only [ite_eq_right h,hit,Option.map_some]
termination_by hi - lo
decreasing_by all_goals omega

/-- Keep the result at the least successful input. Success must be upward closed.
Each input is evaluated at most once, including when the limit is zero. -/
def findWith? (limit : Nat) : Option (Nat × α) :=
  match run 0 with
  | some x => some (0,x)
  | none =>
    if limit = 0 then none else
    (run limit).map (narrowWith run 1 limit)

theorem findWith_eq (limit : Nat) :
    findWith? run limit =
      (find? (fun k => (run k).isSome) limit).bind fun n => (run n).map (Prod.mk n) := by
  unfold findWith? find?
  cases zero : run 0 with
  | some x => simp [zero]
  | none =>
    by_cases h : limit = 0
    · simp [h,zero]
    simp only [zero,ite_eq_right h,Option.isSome_none,Bool.false_eq_true,ite_false]
    by_cases ok : (run limit).isSome
    · obtain ⟨x,hi⟩ := Option.isSome_iff_exists.mp ok
      rw [ite_eq_left ok,hi]
      exact narrowWith_eq run 1 limit x hi
    · have hi : run limit = none := by simpa using ok
      simp [hi]

theorem findWith_spec (check : ∀ n, (run n).isSome ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) (limit : Nat) :
    match findWith? run limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some (n,x) => run n = some x ∧ P n ∧ n ≤ limit ∧ ∀ k, P k → n ≤ k := by
  rw [findWith_eq]
  have spec := find_spec _ P check mono limit
  cases h : find? (fun k => (run k).isSome) limit <;> rw [h] at spec
  · exact spec
  · rename_i n
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp ((check n).mpr spec.1)
    simp only [Option.bind_some,hit,Option.map_some]
    exact ⟨trivial,spec⟩

/-- A successful result satisfies the supplied relation at the least feasible input. -/
theorem findWith_valid (limit : Nat)
    (valid : Nat → α → Prop)
    (correct : ∀ w, match run w with
      | none => ∀ ys, ¬ valid w ys
      | some ys => valid w ys)
    (mono : ∀ {a b ys}, valid a ys → a ≤ b → valid b ys) :
    match findWith? run limit with
    | none => ∀ w, w ≤ limit → ¬ ∃ ys, valid w ys
    | some (w,out) => valid w out ∧ w ≤ limit ∧ ∀ k, (∃ ys, valid k ys) → w ≤ k := by
  have check : ∀ w, (run w).isSome ↔ ∃ ys, valid w ys := by
    intro w
    have ok := correct w
    cases h : run w <;> rw [h] at ok
    · exact iff_of_false (by simp) (fun ⟨ys,v⟩ => ok ys v)
    · exact iff_of_true rfl ⟨_,ok⟩
  have spec := findWith_spec _ run check
    (fun ⟨ys,v⟩ le => ⟨ys,mono v le⟩) limit
  cases h : findWith? run limit with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨w,out⟩ := pair
    rw [h] at spec
    have ok := correct w
    rw [spec.1] at ok
    exact ⟨ok,spec.2.2⟩

end Witness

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
