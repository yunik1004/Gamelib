import Gamelib.Core.Tickets.Count
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Expectation
import Gamelib.Verification.Markov.Basic
import Gamelib.Core.FirstHit.Reach

/-! Cumulative first-hit probabilities through an inclusive deadline. -/

namespace Gamelib

namespace Chain

variable {S : Type} (c : Chain S) [DecidableEq S]

/-- First-hit recurrence with an inclusive deadline. This direct definition can
expand a branching tree. Use byStep to share values across paths. -/
def within (goal : S → Bool) : Nat → S → Rat
  | 0, s => if goal s then 1 else 0
  | n+1, s => if goal s then 1 else (c.step s).expectation (within goal n)

/-- Forward propagation of stopped states agrees with the backward deadline
recurrence. Neither calculation needs a complete list of states. -/
theorem within_eq_reached (goal : S → Bool) (n : Nat) (start : S) :
    c.within goal n start = FirstHit.reached c.step goal start n := by
  induction n generalizing start with
  | zero => rw [within,FirstHit.reached_zero]
  | succ n ih =>
    rw [within,FirstHit.reached_succ]
    split
    · rfl
    · exact congrArg (c.step start).expectation (funext ih)

private def tabulate (f : S → Rat) := c.states.map fun s => (s,f s)

private theorem lookup_tabulate (f : S → Rat) {s : S} (hs : s ∈ c.states) :
    ((c.tabulate f).lookup s).getD 0 = f s := by
  unfold tabulate
  generalize c.states = xs at *
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    by_cases e : x = s
    · simp [e]
    · simp [List.lookup_cons,show (s == x) = false by simp [Ne.symm e],ih (by simpa [Ne.symm e] using hs)]

private theorem expectation_agree (valid : c.support.valid = true) {s : S}
    (hs : s ∈ c.states) {f g : S → Rat} (agree : ∀ t ∈ c.states, f t = g t) :
    (c.step s).expectation f = (c.step s).expectation g := by
  apply Distribution.expectation_congr
  exact fun t w entry pos => agree t ((c.support_valid_iff.mp valid).2 s hs t w entry pos)

private def fillDeadline (start : S) (goal : S → Bool) :
    Nat → List (S × Rat) → Array Rat → Array Rat
  | 0, values, out => out.push ((values.lookup start).getD 0)
  | n+1, values, out =>
    let next := c.tabulate fun s => if goal s then 1 else
      (c.step s).expectation fun t => (values.lookup t).getD 0
    fillDeadline start goal n next (out.push ((values.lookup start).getD 0))

/-- Inclusive cumulative first-hit probabilities at steps zero through the deadline.
Once a goal is reached, later exits cannot erase that hit.
Return none for an invalid support or an unlisted start, even at deadline zero.
For positive deadlines, compiled code indexes the transitions once per call and
reads the previous step's probabilities by array index. -/
def byStep (start : S) (goal : S → Bool) (deadline : Nat) : Option (Array Rat) :=
  if c.support.valid && c.states.contains start then
    some (c.fillDeadline start goal deadline (c.tabulate (c.within goal 0)) #[])
  else none

theorem byStep_eq_none_iff (start : S) (goal : S → Bool) (deadline : Nat) :
    c.byStep start goal deadline = none ↔ c.support.valid = false ∨ start ∉ c.states := by
  cases h : c.support.valid <;> simp [byStep,h]

private theorem tabulate_next (goal : S → Bool) (valid : c.support.valid = true) (i : Nat) :
    (c.tabulate fun s => if goal s then 1 else
      (c.step s).expectation fun t => ((c.tabulate (c.within goal i)).lookup t).getD 0) =
      c.tabulate (c.within goal (i+1)) := by
  apply List.map_congr_left
  intro s hs
  cases h : goal s <;> simp [within,h]
  exact c.expectation_agree valid hs fun t ht => c.lookup_tabulate (c.within goal i) ht

private theorem fillDeadline_spec {start : S} (goal : S → Bool)
    (valid : c.support.valid = true) (mem : start ∈ c.states)
    (n i : Nat) (out : Array Rat) :
    (c.fillDeadline start goal n (c.tabulate (c.within goal i)) out).toList =
      out.toList ++ (List.range (n+1)).map (fun d => c.within goal (i+d) start) := by
  induction n generalizing i out with
  | zero => simp [fillDeadline,c.lookup_tabulate _ mem]
  | succ n ih =>
    rw [fillDeadline,c.tabulate_next goal valid,ih,List.range_succ_eq_map (n := n+1)]
    simp [c.lookup_tabulate _ mem,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem byStep_iff {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat} :
    c.byStep start goal deadline = some out ↔ c.support.valid = true ∧ start ∈ c.states ∧
      out.toList = (List.range (deadline+1)).map (fun i => c.within goal i start) := by
  unfold byStep
  split
  · rename_i h
    simp at h
    simp [h.1,h.2,← Array.toList_inj,c.fillDeadline_spec goal h.1 h.2,eq_comm]
  · rename_i h
    simp at h
    simp
    exact fun v m => (h v m).elim

theorem byStep_get {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat}
    (h : c.byStep start goal deadline = some out) {i : Nat} (le : i ≤ deadline) :
    out[i]? = some (c.within goal i start) := by
  rw [← Array.getElem?_toList,(c.byStep_iff.mp h).2.2,List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

/-- Every cumulative probability in a successful deadline table lies in [0, 1]. -/
theorem byStep_bounds {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat}
    (h : c.byStep start goal deadline = some out) {p : Rat} (mem : p ∈ out) :
    0 ≤ p ∧ p ≤ 1 := by
  rw [← Array.mem_toList_iff,(c.byStep_iff.mp h).2.2] at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rw [within_eq_reached]
  exact Distribution.probability_bounds _ _

/-- A longer deadline cannot reduce the probability of a first visit. -/
theorem byStep_mono {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat}
    (h : c.byStep start goal deadline = some out) : out.toList.Pairwise (· ≤ ·) := by
  rw [(c.byStep_iff.mp h).2.2,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j lt
  rw [within_eq_reached,within_eq_reached]
  exact FirstHit.reached_mono _ _ _ (Nat.le_of_lt lt)

/-- Adjacent entries differ by the probability of first success on the later step. -/
theorem byStep_increment {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat}
    (h : c.byStep start goal deadline = some out) {i : Nat} (next : i+1 < out.size) :
    out[i+1] - out[i] = FirstHit.atStep c.step goal start (i+1) := by
  have size := congrArg List.length (c.byStep_iff.mp h).2.2
  simp at size
  have get (j : Nat) (hj : j < out.size) :
      out[j] = FirstHit.reached c.step goal start j := by
    have eq := c.byStep_get h (i := j) (by omega)
    rw [Array.getElem?_eq_getElem hj,within_eq_reached] at eq
    exact Option.some.inj eq
  rw [get _ next,get i (by omega),FirstHit.atStep_succ]

/-- Recover the mean number of steps from the cumulative table. A miss at the
deadline cannot trigger another step, so omit the final entry. -/
theorem byStep_expectedSteps {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat}
    (h : c.byStep start goal deadline = some out) :
    (out.toList.dropLast.map (fun p => 1 - p)).sum =
      FirstHit.expectedSteps c.step goal start deadline := by
  rw [(c.byStep_iff.mp h).2.2,List.range_succ,List.map_append,List.map_singleton,
    List.dropLast_append_cons,FirstHit.expectedSteps_eq_sum]
  simp [List.map_map,Function.comp_def,c.within_eq_reached]

-- Resolve destinations once. An out-of-range index can only carry zero weight.
private def rows (goal : S → Bool) : List (Option (Distribution Nat)) :=
  c.states.map fun s => if goal s then none else some ((c.step s).map c.states.idxOf)

private def advance (rs : List (Option (Distribution Nat))) (values : Array Rat) :=
  (rs.map fun row => match row with
    | none => 1
    | some d => d.expectation fun i => values[i]?.getD 0).toArray

private def indexedFill (rs : List (Option (Distribution Nat))) (start : Nat) :
    Nat → Array Rat → Array Rat → Array Rat
  | 0, values, out => out.push (values[start]?.getD 0)
  | n+1, values, out =>
    indexedFill rs start n (advance rs values) (out.push (values[start]?.getD 0))

private theorem valueAt (f : S → Rat) {s : S} (hs : s ∈ c.states) :
    (c.states.map f).toArray[c.states.idxOf s]?.getD 0 = f s := by
  rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem
    (List.idxOf_lt_length_iff.mpr hs),List.getElem_idxOf]
  rfl

private theorem advance_eq (goal : S → Bool) (valid : c.support.valid = true) (i : Nat) :
    advance (c.rows goal) (c.states.map (c.within goal i)).toArray =
      (c.states.map (c.within goal (i+1))).toArray := by
  unfold advance rows
  rw [List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro s hs
  cases h : goal s <;> simp [within,h,Distribution.expectation_map,-List.getElem?_toArray]
  apply c.expectation_agree valid hs
  exact fun t ht => c.valueAt _ ht

private theorem indexedFill_eq {start : S} (goal : S → Bool)
    (valid : c.support.valid = true) (mem : start ∈ c.states)
    (n i : Nat) (out : Array Rat) :
    indexedFill (c.rows goal) (c.states.idxOf start) n (c.states.map (c.within goal i)).toArray out =
      c.fillDeadline start goal n (c.tabulate (c.within goal i)) out := by
  induction n generalizing i out with
  | zero => rw [indexedFill,fillDeadline,c.valueAt _ mem,c.lookup_tabulate _ mem]
  | succ n ih =>
    rw [indexedFill,c.advance_eq goal valid,c.valueAt _ mem,ih,fillDeadline,c.lookup_tabulate _ mem]
    rw [c.tabulate_next goal valid]

private def indexedByStep (start : S) (goal : S → Bool) (deadline : Nat) : Option (Array Rat) :=
  if c.support.valid && c.states.contains start then
    if deadline == 0 then some #[c.within goal 0 start] else
      some (indexedFill (c.rows goal) (c.states.idxOf start) deadline
        (c.states.map (c.within goal 0)).toArray #[])
  else none

@[csimp] private theorem byStep_fast : @byStep = @indexedByStep := by
  funext S c inst start goal deadline
  unfold byStep indexedByStep
  split
  · rename_i h
    simp only [Bool.and_eq_true,List.contains_iff_mem] at h
    split
    · rename_i zero
      simp [eq_of_beq zero,fillDeadline,c.lookup_tabulate _ h.2]
    · rw [c.indexedFill_eq goal h.1 h.2]
  · rfl

end Chain
end Gamelib
