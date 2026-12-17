/-! Intersect half-open natural-number ranges, find the nearest value and diagnose conflicts. -/

namespace Gamelib

/-- A natural-number range includes its lower bound. A missing stop means no upper bound. -/
structure Band (Output : Type) where
  label : String
  first : Nat
  stop : Option Nat
  output : Output

namespace Band
variable {O : Type} (rows : List (Band O))

def accepts (row : Band O) (n : Nat) : Bool :=
  row.first ≤ n && !(row.stop.any (· ≤ n))

section Intersection
variable {A : Type} (base : Band O) (limits : List (Band A))

/-- Restrict the base range while retaining its label and output. -/
def intersect (limit : Band A) : Band O :=
  {base with first := max base.first limit.first
             stop := match base.stop, limit.stop with
               | some a, some b => some (min a b)
               | none, b => b
               | a, none => a}

theorem intersect_accepts (limit : Band A) (n : Nat) :
    (base.intersect limit).accepts n ↔ base.accepts n ∧ limit.accepts n := by
  cases h : base.stop <;> cases k : limit.stop <;>
    simp [intersect,accepts,h,k] <;> omega

theorem fold_accepts (n : Nat) :
    (limits.foldl intersect base).accepts n ↔
      base.accepts n ∧ ∀ b ∈ limits, b.accepts n := by
  induction limits generalizing base with
  | nil => simp
  | cons b bs ih => simp [ih,intersect_accepts,and_assoc]

private theorem accepts_first (n : Nat) (h : base.accepts n) : base.accepts base.first := by
  cases k : base.stop <;> simp [accepts,k] at h ⊢ <;> omega

/-- Intersect all restrictions. An empty intersection has no result. -/
def common : Option (Band O) :=
  let out := limits.foldl intersect base
  if out.accepts out.first then some out else none

theorem common_spec :
    match base.common limits with
    | none => ∀ n, ¬ (base.accepts n ∧ ∀ b ∈ limits, b.accepts n)
    | some out => out.accepts out.first ∧ out.label = base.label ∧ out.output = base.output ∧
        ∀ n, out.accepts n ↔ base.accepts n ∧ ∀ b ∈ limits, b.accepts n := by
  unfold common
  dsimp only
  by_cases pass : (limits.foldl intersect base).accepts (limits.foldl intersect base).first
  · rw [ite_eq_left pass]
    refine ⟨pass,?_,?_,base.fold_accepts limits⟩
    all_goals
      clear pass
      induction limits generalizing base with
      | nil => rfl
      | cons b bs ih => exact ih (base.intersect b)
  · rw [ite_eq_right pass]
    exact fun n h => pass (accepts_first _ n ((base.fold_accepts limits n).mpr h))

end Intersection

/-- Move an integer to the nearest accepted value, preserving it if possible. -/
def closest? (row : Band O) (target : Nat) : Option Nat :=
  if row.accepts row.first then
    some (match row.stop with
      | none => max row.first target
      | some stop => max row.first (min target (stop - 1)))
  else none

theorem closest?_spec (row : Band O) (target : Nat) :
    match row.closest? target with
    | none => ∀ n, ¬ row.accepts n
    | some n => row.accepts n ∧ ∀ m, row.accepts m → m ≠ n →
        (n - target) + (target - n) < (m - target) + (target - m) := by
  unfold closest?
  by_cases pass : row.accepts row.first
  · rw [ite_eq_left pass]
    cases e : row.stop <;> simp [accepts,e] at pass ⊢ <;> constructor <;> intros <;> omega
  · rw [ite_eq_right pass]
    exact fun n h => pass (row.accepts_first n h)

/-- Find two rows with no shared input. A row with an empty range can
conflict with itself. Ties follow the input order. -/
def conflict : Option (Band O × Band O) := do
  let n ← (rows.map Band.first).max?
  let a ← rows.find? fun r => r.first == n
  let b ← rows.find? fun r => !r.accepts n
  return (a,b)

theorem conflict_spec :
    match conflict rows with
    | none => ∃ n, ∀ row ∈ rows, row.accepts n
    | some (a,b) => a ∈ rows ∧ b ∈ rows ∧ ∀ n, ¬ (a.accepts n ∧ b.accepts n) := by
  unfold conflict
  cases h : (rows.map Band.first).max? with
  | none =>
    have nil := List.max?_eq_none_iff.mp h
    simp at nil
    subst rows
    exact ⟨0,by simp⟩
  | some n =>
    obtain ⟨m,top⟩ := List.max?_eq_some_iff.mp h
    obtain ⟨w,mw,hw⟩ := List.mem_map.mp m
    simp only [Option.bind_eq_bind,Option.bind]
    cases ha : rows.find? (fun r => r.first == n) with
    | none => exact False.elim (List.find?_eq_none.mp ha w mw (by simp [hw]))
    | some a =>
      simp only
      cases hb : rows.find? (fun r => !r.accepts n) with
      | none =>
        refine ⟨n,fun r hr => ?_⟩
        simpa using List.find?_eq_none.mp hb r hr
      | some b =>
        refine ⟨List.mem_of_find?_eq_some ha,List.mem_of_find?_eq_some hb,fun k both => ?_⟩
        have left : a.first = n := by simpa using List.find?_some ha
        have start := top b.first (List.mem_map_of_mem (List.mem_of_find?_eq_some hb))
        have bad : ¬ b.accepts n := by simpa using List.find?_some hb
        obtain ⟨x,y⟩ := both
        have le : a.first ≤ k := by
          simp [accepts] at x
          exact x.1
        apply bad
        cases e : b.stop <;> simp [accepts,e,start] at y ⊢ <;> omega

/-- Keep the range and label when projecting a rule's output for comparison. -/
def mapOutput {A : Type} (f : O → A) (row : Band O) : Band A :=
  ⟨row.label,row.first,row.stop,f row.output⟩

end Band
end Gamelib
