import Gamelib.Simulation.Exchange.Indexed

/-! Keep one balance index across an ordered exchange sequence. -/

namespace Gamelib.Exchange

variable {K : Type} [DecidableEq K] [Hashable K]

private def runFrom (base : Stock K) (balances : Balances K) (index : Nat) :
    List (Exchange K) → Except Nat (Stock K)
  | [] => .ok (readStock base balances)
  | e :: rest =>
    match e.settleInto base balances with
    | none => .error index
    | some next => runFrom base next (index+1) rest

/-- Share one hash map across all steps. Return the final stock or the
zero-based index of the first unpaid exchange. -/
def runIndexed (stock : Stock K) (es : List (Exchange K)) : Except Nat (Stock K) :=
  runFrom stock ∅ 0 es

private theorem runFrom_eq (base : Stock K) (balances : Balances K) (index : Nat)
    (es : List (Exchange K)) :
    runFrom base balances index es =
      (runChecked (readStock base balances) es).mapError (index + ·) := by
  induction es generalizing balances index with
  | nil => rfl
  | cons e es ih =>
    rw [runFrom, runChecked_cons, ← settleInto_eq]
    cases e.settleInto base balances with
    | none => simp [Except.mapError]
    | some next =>
      simp only [Option.map_some, ih]
      cases runChecked (readStock base next) es <;> simp [Except.mapError] <;> omega

/-- Both settlement methods agree on every key and on the exact failure index. -/
theorem runIndexed_eq (stock : Stock K) (es : List (Exchange K)) :
    runIndexed stock es = runChecked stock es := by
  rw [runIndexed, runFrom_eq, readStock_empty]
  cases runChecked stock es <;> simp [Except.mapError]

/-- Splitting a run at a batch boundary preserves the failure index when
errors in the second batch are offset by the first batch's length. -/
theorem runIndexed_append (s : Stock K) (xs ys : List (Exchange K)) :
    runIndexed s (xs ++ ys) = (runIndexed s xs).bind fun next =>
      (runIndexed next ys).mapError (xs.length + ·) := by
  simp only [runIndexed_eq, runChecked_append]

end Gamelib.Exchange
