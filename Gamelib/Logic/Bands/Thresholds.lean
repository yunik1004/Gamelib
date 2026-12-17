import Gamelib.Logic.Bands.Table

/-! Build a partition from ordered thresholds, including repeated thresholds. -/

namespace Gamelib.Band
variable {O : Type} (rows : List (Band O))

section Steps

variable (key : O → Nat)

private def stepRows (lo : Nat) (current : Option O) : List O → List (Band (Option O))
  | [] => [⟨toString lo,lo,none,current⟩]
  | x::xs =>
    let tail := stepRows (key x) (some x) xs
    if lo < key x then ⟨toString lo,lo,some (key x),current⟩ :: tail else tail

/-- Turn choices in ascending threshold order into labeled ranges. Each range
starts at its label. The initial gap, if any, has output none. At equal
thresholds the last choice wins. -/
def fromThresholds (choices : List O) := stepRows key 0 none choices

private def collectSteps (lo : Nat) (current : Option O) (acc : List (Band (Option O))) :
    List O → List (Band (Option O))
  | [] => (⟨toString lo,lo,none,current⟩ :: acc).reverse
  | x::xs =>
    let hi := key x
    let out := if lo < hi then ⟨toString lo,lo,some hi,current⟩ :: acc else acc
    collectSteps hi (some x) out xs

private theorem collectSteps_eq (lo : Nat) (current : Option O) (acc : List (Band (Option O)))
    (choices : List O) :
    collectSteps key lo current acc choices = acc.reverse ++ stepRows key lo current choices := by
  induction choices generalizing lo current acc with
  | nil => simp [collectSteps,stepRows]
  | cons x xs ih =>
    by_cases h : lo < key x <;> simp [collectSteps,stepRows,h,ih]

private def fromThresholdsTR (choices : List O) := collectSteps key 0 none [] choices

@[csimp] private theorem fromThresholds_eq : @fromThresholds = @fromThresholdsTR := by
  funext O f xs
  simp [fromThresholds,fromThresholdsTR,collectSteps_eq]

private theorem stepRows_spec (choices : List O)
    (sorted : choices.Pairwise (fun a b => key a ≤ key b))
    (lo : Nat) (current : Option O) (lower : ∀ x ∈ choices, lo ≤ key x) (n : Nat) :
    let d := table (stepRows key lo current choices)
    (d.labels n).length = (if lo ≤ n then 1 else 0) ∧
    (lo ≤ n → d.run n = some ((choices.reverse.find? (fun x => key x ≤ n)).or current)) := by
  induction choices generalizing lo current with
  | nil =>
    by_cases h : lo ≤ n <;>
      simp [stepRows,table,Decision.labels,Decision.run,Decision.explain,onValue,accepts,h]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have le := lower x (by simp)
    obtain ⟨len,run⟩ := ih tail (key x) (some x) head
    rw [stepRows]
    dsimp only
    rw [List.reverse_cons,List.find?_append]
    by_cases active : key x ≤ n
    · have hit := run active
      have before : lo ≤ n := Nat.le_trans le active
      have rhs : ((xs.reverse.find? (fun y => key y ≤ n)).or
          ([x].find? (fun y => key y ≤ n))).or current =
          (xs.reverse.find? (fun y => key y ≤ n)).or (some x) := by
        cases xs.reverse.find? (fun y => key y ≤ n) <;> simp [active,Option.or]
      rw [rhs]
      simp only [active,ite_true] at len
      split
      · simp only [table,List.map_cons] at hit len ⊢
        rw [Decision.skip _ _ _ (by simp [onValue,accepts,active])]
        refine ⟨?_,fun _ => hit⟩
        simp only [Decision.labels,List.filter_cons] at len ⊢
        rw [ite_eq_right (by simp [onValue,accepts,active]),len]
      · exact ⟨by simpa [before] using len,fun _ => hit⟩
    · have miss : xs.reverse.find? (fun y => key y ≤ n) = none := by
        apply List.find?_eq_none.mpr
        intro y hy
        have := head y (List.mem_reverse.mp hy)
        simp; omega
      simp only [active,ite_false] at len
      by_cases before : lo ≤ n
      · rw [ite_eq_left (show lo < key x by omega)]
        simp only [table,List.map_cons] at len ⊢
        rw [Decision.first _ _ _ (by simp [onValue,accepts,before,active])]
        constructor
        · simp only [Decision.labels,List.filter_cons] at len ⊢
          rw [ite_eq_left (by simp [onValue,accepts,before,active]),List.map_cons,List.length_cons,len,ite_eq_left before]
        · simp [onValue,active,miss,Option.or]
      · split
        · simp only [table,List.map_cons,Decision.labels] at len ⊢
          simp only [List.filter_cons]
          rw [ite_eq_right (by simp [onValue,accepts,before]),len]
          exact ⟨rfl,fun h => False.elim (before h)⟩
        · exact ⟨by simpa [before] using len,fun h => False.elim (before h)⟩

theorem fromThresholds_partitioned (choices : List O)
    (sorted : choices.Pairwise (fun a b => key a ≤ key b)) :
    partitioned (fromThresholds key choices) := by
  apply (partitioned_iff _).mpr
  intro n
  simpa [fromThresholds] using
    (stepRows_spec key choices sorted 0 none (fun _ _ => Nat.zero_le _) n).1

theorem resolve_fromThresholds (choices : List O)
    (sorted : choices.Pairwise (fun a b => key a ≤ key b)) (n : Nat) :
    resolve (fromThresholds key choices) (fromThresholds_partitioned key choices sorted) n =
      choices.reverse.find? (fun x => key x ≤ n) := by
  unfold resolve
  apply (Decision.resolve_eq _ _ _ _).mpr
  have h := (stepRows_spec key choices sorted 0 none (fun _ _ => Nat.zero_le _) n).2 (Nat.zero_le _)
  simpa [fromThresholds] using h

end Steps

end Gamelib.Band
