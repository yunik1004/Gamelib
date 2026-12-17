import Gamelib.Core.Threshold.Basic

namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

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
    let n := leastFrom (fun k => (run k).isSome) lo hi
    some (narrowWith run lo hi best) = (run n).map (Prod.mk n) := by
  dsimp only
  rw [narrowWith,leastFrom]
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

/-- Search from zero through a known passing upper bound. Supply the result
already obtained at that bound. The search never evaluates the upper bound again.
Success must be upward closed. -/
def leastWith (upper : Nat) (best : α) : Nat × α :=
  narrowWith run 0 upper best

theorem leastWith_eq (upper : Nat) (best : α) (hit : run upper = some best) :
    let n := least (fun k => (run k).isSome) upper
    some (leastWith run upper best) = (run n).map (Prod.mk n) :=
  narrowWith_eq run 0 upper best hit

theorem leastWith_spec (check : ∀ n, (run n).isSome ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) {upper : Nat} {best : α}
    (hit : run upper = some best) :
    let result := leastWith run upper best
    run result.1 = some result.2 ∧ P result.1 ∧ result.1 ≤ upper ∧
      ∀ k, P k → result.1 ≤ k := by
  have ok := (check upper).mp (by simp [hit])
  obtain ⟨pass,first⟩ := least_spec _ P check mono upper ok
  obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp ((check _).mpr pass)
  have eq := leastWith_eq run upper best hit
  dsimp only at eq ⊢
  rw [found,Option.map_some,Option.some.injEq] at eq
  rw [eq]
  exact ⟨found,pass,first upper ok,first⟩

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

private theorem narrow_boundary (lo hi : Nat) (le : lo ≤ hi) (pos : 0 < lo)
    (miss : ¬ test (lo-1)) (hit : test hi) :
    let n := leastFrom test lo hi
    lo ≤ n ∧ n ≤ hi ∧ test n ∧ ¬ test (n-1) := by
  rw [leastFrom]
  split
  · dsimp only
    split
    · rename_i yes
      obtain ⟨a,b,c,d⟩ := narrow_boundary lo ((lo+hi)/2) (by omega) pos miss yes
      exact ⟨a,by omega,c,d⟩
    · rename_i no
      obtain ⟨a,b,c,d⟩ := narrow_boundary ((lo+hi)/2+1) hi (by omega) (by omega)
        (by simpa using no) hit
      exact ⟨by omega,b,c,d⟩
  · have eq : lo = hi := by omega
    subst lo
    exact ⟨le,le,hit,miss⟩
termination_by hi-lo
decreasing_by all_goals omega

/-- Even without monotonicity, a hit is at zero or immediately follows a miss.
A negative result rules out the cap itself. Earlier hits may exist. -/
theorem findWith_boundary (limit : Nat) :
    match findWith? run limit with
    | none => run limit = none
    | some (n,x) => run n = some x ∧ n ≤ limit ∧ (n = 0 ∨ run (n-1) = none) := by
  unfold findWith?
  cases zero : run 0 with
  | some x => exact ⟨zero,Nat.zero_le _,.inl rfl⟩
  | none =>
    by_cases eq : limit = 0
    · subst limit; simpa using zero
    rw [ite_eq_right eq]
    cases hit : run limit with
    | none => rfl
    | some x =>
      have spec := narrow_boundary (fun k => (run k).isSome) 1 limit (by omega)
        (by decide) (by simp [zero]) (by simp [hit])
      obtain ⟨_,bound,ok,prev⟩ := spec
      obtain ⟨y,found⟩ := Option.isSome_iff_exists.mp ok
      have result := narrowWith_eq run 1 limit x hit
      dsimp only at result
      rw [found] at result
      simp only [Option.map_some]
      simp only [Option.map_some,Option.some.injEq] at result
      rw [result]
      exact ⟨found,bound,.inr (by simpa using prev)⟩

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

/-- Keep the result at the greatest successful input through the inclusive limit.
Success must be downward closed. Each input is evaluated at most once. -/
def greatestWith? (limit : Nat) : Option (Nat × α) :=
  (findWith? (fun n => run (limit - n)) limit).map fun (n,x) => (limit - n,x)

theorem greatestWith_eq (limit : Nat) :
    greatestWith? run limit =
      (greatest? (fun k => (run k).isSome) limit).bind fun n => (run n).map (Prod.mk n) := by
  rw [greatestWith?,findWith_eq,greatest?]
  cases find? (fun n => (run (limit - n)).isSome) limit with
  | none => rfl
  | some n =>
    simp only [Option.map_some,Option.bind_some]
    cases run (limit - n) <;> rfl

theorem greatestWith_spec (check : ∀ n, (run n).isSome ↔ P n)
    (down : ∀ {a b}, P b → a ≤ b → P a) (limit : Nat) :
    match greatestWith? run limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some (n,x) => run n = some x ∧ P n ∧ n ≤ limit ∧ ∀ k, k ≤ limit → P k → k ≤ n := by
  rw [greatestWith_eq]
  have spec := greatest_spec _ P check down limit
  cases h : greatest? (fun k => (run k).isSome) limit <;> rw [h] at spec
  · exact spec
  · rename_i n
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp ((check n).mpr spec.1)
    simp only [Option.bind_some,hit,Option.map_some]
    exact ⟨trivial,spec⟩

end Witness

end Gamelib.Threshold
