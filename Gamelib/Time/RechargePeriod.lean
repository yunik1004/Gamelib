import Gamelib.Core.Threshold.Basic
import Gamelib.Time.ParallelRecharge

namespace Gamelib.Recharge

inductive Mode where
  | serial
  | parallel
  deriving DecidableEq, Repr

/-- Positive integer periods that serve the entire trace from a full pool. -/
inductive PeriodLimit where
  | impossible
  | through (last : Nat)
  | unbounded
  deriving DecidableEq, Repr

def PeriodLimit.allows (limit : PeriodLimit) (period : Nat) : Bool :=
  0 < period && match limit with
    | .impossible => false
    | .through last => period ≤ last
    | .unbounded => true

namespace Mode
variable (mode : Mode) (capacity : Nat) (rs : List Request)

def required (period : Nat) (pos : 0 < period := by decide) :=
  match mode with
  | .serial => minimumCapacity period rs pos
  | .parallel => Parallel.minimumCapacity period rs pos

theorem required_mono {a b : Nat} (pos : 0 < a) (le : a ≤ b) :
    mode.required rs a pos ≤ mode.required rs b (Nat.lt_of_lt_of_le pos le) := by
  cases mode
  · exact minimumCapacity_mono rs pos le
  · exact Parallel.minimumCapacity_mono rs pos le

theorem required_le_requested (period : Nat) (pos : 0 < period) :
    mode.required rs period pos ≤ requested rs := by
  have top := minimumCapacity_le_requested period rs pos
  cases mode
  · exact top
  · exact Nat.le_trans (parallel_minimum_le_serial period rs pos) top

theorem required_of_short {period : Nat} (short : duration rs < period) :
    mode.required rs period (by omega) = requested rs := by
  apply Nat.le_antisymm (mode.required_le_requested ..)
  have lower := Parallel.requested_le_minimumCapacity rs short
  cases mode
  · exact Nat.le_trans lower (parallel_minimum_le_serial _ rs (by omega))
  · exact lower

/-- Use the trace duration as a finite search bound when some uses must return. -/
def periodLimit : PeriodLimit :=
  if requested rs ≤ capacity then .unbounded else
  match Threshold.greatest? (fun k => decide (mode.required rs (k+1) (by omega) ≤ capacity))
      (duration rs) with
  | none => .impossible
  | some k => .through (k+1)

theorem periodLimit_spec :
    match mode.periodLimit capacity rs with
    | .impossible => ∀ n (pos : 0 < n), capacity < mode.required rs n pos
    | .through last => 0 < last ∧ ∀ n (pos : 0 < n),
        mode.required rs n pos ≤ capacity ↔ n ≤ last
    | .unbounded => ∀ n (pos : 0 < n), mode.required rs n pos ≤ capacity := by
  unfold periodLimit
  by_cases enough : requested rs ≤ capacity
  · rw [ite_eq_left enough]
    exact fun n pos => Nat.le_trans (mode.required_le_requested rs n pos) enough
  rw [ite_eq_right enough]
  let ok := fun k => mode.required rs (k+1) (by omega) ≤ capacity
  have down : ∀ {a b : Nat}, ok b → a ≤ b → ok a :=
    fun pass le => Nat.le_trans (mode.required_mono rs (Nat.succ_pos _) (Nat.succ_le_succ le)) pass
  have bound : ∀ k, ok k → k ≤ duration rs := by
    intro k pass
    apply Nat.le_of_not_gt
    intro gt
    unfold ok at pass
    rw [mode.required_of_short rs (show duration rs < k + 1 by omega)] at pass
    exact enough pass
  have spec := Threshold.greatest_spec (fun k => decide (ok k)) ok
    (fun _ => by simp) down (duration rs)
  cases h : Threshold.greatest? (fun k => decide (ok k)) (duration rs) with
  | none =>
    rw [h] at spec
    intro n pos
    cases n with
    | zero => contradiction
    | succ k => exact Nat.lt_of_not_ge fun pass => spec k (bound k pass) pass
  | some k =>
    rw [h] at spec
    refine ⟨Nat.succ_pos _,?_⟩
    intro n pos
    cases n with
    | zero => contradiction
    | succ t =>
      exact ⟨fun pass => Nat.succ_le_succ (spec.2.2 t (bound t pass) pass),
        fun le => down spec.1 (Nat.le_of_succ_le_succ le)⟩

theorem allows_iff (p : Recharge) :
    (mode.periodLimit p.capacity rs).allows p.period ↔
      (match mode with
       | .serial => (p.full.run rs).2
       | .parallel => (p.parallelFull.run rs).2) = [] := by
  have result : (mode.periodLimit p.capacity rs).allows p.period ↔
      mode.required rs p.period p.positive ≤ p.capacity := by
    have spec := mode.periodLimit_spec p.capacity rs
    cases h : mode.periodLimit p.capacity rs <;> rw [h] at spec
    · exact iff_of_false (by simp [PeriodLimit.allows]) (Nat.not_le_of_gt (spec _ p.positive))
    · simpa [PeriodLimit.allows,p.positive] using (spec.2 _ p.positive).symm
    · exact iff_of_true (by simp [PeriodLimit.allows,p.positive]) (spec _ p.positive)
  rw [result]
  cases mode
  · exact (minimumCapacity_spec p rs).symm
  · exact (Parallel.minimumCapacity_spec p rs).symm

end Mode
end Gamelib.Recharge
