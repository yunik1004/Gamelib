import Gamelib.Core.Foundation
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
