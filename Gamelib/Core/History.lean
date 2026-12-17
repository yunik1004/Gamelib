import Gamelib.Core.Foundation.Sum

namespace Gamelib

variable {α : Type}

/-- The first accepted value remains fixed across retries. -/
def latch (stored : Option α) (value : α) : α := stored.getD value

theorem latch_stable (stored : Option α) (a b : α) :
    latch (some (latch stored a)) b = latch stored a := rfl

def recoverValid (valid : α → Bool) (primary backup : α) : Option α :=
  [primary, backup].find? valid

/-- Counters belong to the issuing category, independently of live entities. -/
def issueSerial [DecidableEq α] (last : α → Nat) (category : α) : Nat × (α → Nat) :=
  let serial := last category + 1
  (serial, fun c => if c = category then serial else last c)

theorem issueSerial_increases [DecidableEq α] (last : α → Nat) (c : α) :
    (issueSerial last c).1 < (issueSerial (issueSerial last c).2 c).1 := by
  simp [issueSerial]

inductive Crossing where
  | reach | exceed

def Crossing.fires (mode : Crossing) (threshold before after : Nat) : Bool :=
  match mode with
  | .reach => before < threshold && threshold ≤ after
  | .exceed => before ≤ threshold && threshold < after

/-- Integral of a piecewise constant count over (duration, count) samples. -/
def countTime (samples : List (Nat × Nat)) : Nat :=
  (samples.map fun (duration, count) => duration * count).sum

private def countTimeTR (samples : List (Nat × Nat)) : Nat :=
  sumBy (fun (duration, count) => duration * count) samples

@[csimp] private theorem countTime_fast : countTime = countTimeTR := rfl

/-- Nearest-rank percentile. An empty sample or an invalid percentile has no rank. -/
def nearestRank (percent : Nat) (values : List Nat) : Option Nat :=
  if percent == 0 || percent > 100 then none
  else values.mergeSort[(percent * values.length + 99) / 100 - 1]?

end Gamelib

namespace Gamelib

/-- The latest boundary at or before a value preserves all boundary comparisons. -/
theorem boundaryRepresentative (cuts : List Nat) (x : Nat) (nonempty : ∃ n ∈ cuts, n ≤ x) :
    ∃ y ∈ cuts, y ≤ x ∧ ∀ n ∈ cuts, n ≤ x ↔ n ≤ y := by
  let prior := cuts.filter (· ≤ x)
  obtain ⟨n,mem,le⟩ := nonempty
  have hn : n ∈ prior := List.mem_filter.mpr ⟨mem,decide_eq_true le⟩
  have h := List.ne_nil_of_mem hn
  let y := prior.max h
  obtain ⟨my,byx⟩ := List.mem_filter.mp (List.max_mem h)
  have yx : y ≤ x := of_decide_eq_true byx
  refine ⟨y,my,yx,fun k hk => ⟨fun kx => ?_,fun ky => Nat.le_trans ky yx⟩⟩
  have hp : k ∈ prior := List.mem_filter.mpr ⟨hk,decide_eq_true kx⟩
  exact List.le_max_of_mem hp

end Gamelib

namespace Gamelib

/-- The first unequal events. A missing side means that trace ended. -/
structure TraceDiff (E : Type) where
  index : Nat
  expected : Option E
  actual : Option E
  deriving Repr, DecidableEq

namespace TraceDiff
variable {E : Type} [DecidableEq E]

private def scan (i : Nat) : List E → List E → Option (TraceDiff E)
  | [], [] => none
  | [], y :: _ => some ⟨i,none,some y⟩
  | x :: _, [] => some ⟨i,some x,none⟩
  | x :: xs, y :: ys =>
    if x = y then scan (i+1) xs ys else some ⟨i,some x,some y⟩

/-- Compare two traces from index zero, stopping at the first difference. -/
def find (expected actual : List E) := scan 0 expected actual

private theorem scan_spec (i : Nat) (xs ys : List E) :
    match scan i xs ys with
    | none => xs = ys
    | some d => ∃ n, d.index = i+n ∧ xs.take n = ys.take n ∧
        xs[n]? = d.expected ∧ ys[n]? = d.actual ∧ d.expected ≠ d.actual := by
  induction xs generalizing i ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact ⟨0,rfl,rfl,rfl,rfl,by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨0,rfl,rfl,rfl,rfl,by simp⟩
    | cons y ys =>
      rw [scan]
      by_cases same : x = y
      · rw [ite_eq_left same]
        subst y
        have spec := ih (i+1) ys
        cases eq : scan (i+1) xs ys <;> rw [eq] at spec
        · exact congrArg (List.cons x) spec
        · obtain ⟨n,pos,before,left,right,ne⟩ := spec
          exact ⟨n+1,by omega,by simp [before],left,right,ne⟩
      · rw [ite_eq_right same]
        exact ⟨0,rfl,rfl,rfl,rfl,by simp [same]⟩

theorem find_spec (xs ys : List E) :
    match find xs ys with
    | none => xs = ys
    | some d => xs.take d.index = ys.take d.index ∧
        xs[d.index]? = d.expected ∧ ys[d.index]? = d.actual ∧ d.expected ≠ d.actual := by
  have spec := scan_spec 0 xs ys
  unfold find
  cases eq : scan 0 xs ys <;> rw [eq] at spec
  · exact spec
  · obtain ⟨n,pos,rest⟩ := spec
    simp only [Nat.zero_add] at pos
    subst n
    exact rest

theorem find_none_iff (xs ys : List E) : find xs ys = none ↔ xs = ys := by
  have spec := find_spec xs ys
  cases eq : find xs ys <;> rw [eq] at spec
  · simp [spec]
  · simp only [reduceCtorEq,false_iff]
    rintro rfl
    exact spec.2.2.2 (spec.2.1.symm.trans spec.2.2.1)

end TraceDiff
end Gamelib
