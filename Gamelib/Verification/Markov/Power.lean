import Gamelib.Core.Memo
import Gamelib.Core.Probability.Compact
import Gamelib.Verification.Markov.Deadline

/-! Exact long-horizon transition kernels by repeated squaring. -/

namespace Gamelib.Chain
variable {S : Type} (c : Chain S)

/-- Reference recurrence for a terminal score after exactly n steps. -/
def expectedAfter (score : S → Rat) : Nat → S → Rat
  | 0 => score
  | n+1 => fun s => (c.step s).expectation (expectedAfter score n)

theorem expectedAfter_add (score : S → Rat) (a b : Nat) :
    c.expectedAfter score (a+b) = c.expectedAfter (c.expectedAfter score b) a := by
  induction a with
  | zero => simp [expectedAfter]
  | succ n ih => rw [Nat.succ_add,expectedAfter,ih,expectedAfter]

variable [DecidableEq S]

-- Isolate tabulation so specializing a lookup cannot rebuild the previous
-- binary level for every state in the current level.
@[noinline, nospecialize] private def square (states : List S) (half : Memoized S (Distribution S)) :=
  memoList states fun s => ((half.run s).bind half.run).compact

/-- Prepare one shared distribution per listed state and binary level.
Unlisted states fall back to direct calculation. Supply a closed list of distinct
states to share all intermediate queries. Exact weights can still grow with time.
Compaction preserves probabilities but may change ticket order. -/
def power (n : Nat) : Memoized S (Distribution S) :=
  if h : n = 0 then ⟨Distribution.certain⟩
  else if n = 1 then memoList c.states c.step
  else
    let twice := square c.states (power (n/2))
    if n % 2 = 0 then twice
    else memoList c.states fun s => ((c.step s).bind twice.run).compact
termination_by n

theorem power_expectation (n : Nat) (score : S → Rat) (s : S) :
    ((c.power n).run s).expectation score = c.expectedAfter score n s := by
  induction n using Nat.strongRecOn generalizing score s with
  | ind n ih =>
    rw [power]
    split
    · subst n; exact Distribution.expectation_certain s score
    split
    · subst n; rw [memoList_eq]; rfl
    have smaller : n/2 < n := by omega
    let half := (c.power (n/2)).run
    let twice := memoList c.states fun x => ((half x).bind half).compact
    have double : (fun t => (twice.run t).expectation score) =
        c.expectedAfter score (n/2 + n/2) := by
      funext t
      simp only [twice,half,memoList_eq,Distribution.expectation_compact,
        Distribution.expectation_bind,ih _ smaller,expectedAfter_add]
    change ((if n % 2 = 0 then twice else memoList c.states fun x =>
      ((c.step x).bind twice.run).compact).run s).expectation score = _
    split
    · exact (congrFun double s).trans (by rw [show n/2 + n/2 = n by omega])
    · rw [memoList_eq,Distribution.expectation_compact,Distribution.expectation_bind,double]
      exact (congrArg (fun m => c.expectedAfter score m s)
        (show n/2 + n/2 + 1 = n by omega))

/-- First-hit probability by an inclusive deadline, including the start. -/
def withinFast (goal : S → Bool) (n : Nat) (start : S) :=
  (((c.absorb goal).power n).run start).probability goal

theorem withinFast_eq (goal : S → Bool) (n : Nat) (start : S) :
    c.withinFast goal n start = c.within goal n start := by
  rw [withinFast,Distribution.probability,power_expectation]
  have hit (s : S) (h : goal s) (k : Nat) : c.within goal k s = 1 := by
    cases k <;> simp [within,h]
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [expectedAfter,absorb_step,within]
    split
    · rename_i h
      rw [Distribution.expectation_certain,ih,hit start h]
    · rw [funext ih]

end Gamelib.Chain
