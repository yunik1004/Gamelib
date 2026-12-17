import Gamelib.Presentation.CuePool.Choice
import Gamelib.Verification.Assignment.Isolation

/-! Isolate a minimal conflict among labeled cue pools. -/

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (through : Nat)

variable {L : Type} (pool : L → CuePool E C I) (labels : List L)
  (fixed options : Timeline Nat (Cue E C I))

private theorem choice_spec :
    match plan.chooseCues? through (labels.map pool) fixed options with
    | none => ¬ ∃ xs, plan.FitsPools through pool labels fixed options xs
    | some xs => plan.FitsPools through pool labels fixed options xs ∧
        ∀ ys, plan.FitsPools through pool labels fixed options ys → xs.length ≤ ys.length := by
  have h := plan.chooseCues_spec through (labels.map pool) fixed options
  have eq (xs : Timeline Nat (Cue E C I)) :
      (∀ p ∈ labels.map pool, p.fits (fixed ++ xs)) ↔
        ∀ l ∈ labels, (pool l).fits (fixed ++ xs) := by simp
  cases hit : plan.chooseCues? through (labels.map pool) fixed options <;> rw [hit] at h
  · exact fun ⟨xs,m,pass,safe⟩ => h xs m pass ((eq xs).mpr safe)
  · obtain ⟨m,pass,safe,best⟩ := h
    exact ⟨⟨m,pass,(eq _).mp safe⟩,fun ys ⟨sub,ok,fits⟩ => best ys sub ok ((eq ys).mpr fits)⟩

inductive PoolDiagnosis (E C I L : Type) where
  | chosen (additions : Timeline Nat (Cue E C I))
  | unavailable
  | conflict (core : List L)
  deriving DecidableEq, Repr

/-- Keep rules, fixed cues and offers unchanged while isolating conflicting pool labels. -/
def diagnosePools : PoolDiagnosis E C I L :=
  match plan.chooseCues? through (labels.map pool) fixed options with
  | some xs => .chosen xs
  | none =>
    let test := fun ls => plan.canChooseCuesWithPools through pool ls fixed options
    if test [] then .conflict (Assignment.isolate test labels) else .unavailable

theorem diagnosePools_spec :
    let feasible := fun ls => ∃ xs, plan.FitsPools through pool ls fixed options xs
    match plan.diagnosePools through pool labels fixed options with
    | .chosen xs => plan.FitsPools through pool labels fixed options xs ∧
        ∀ ys, plan.FitsPools through pool labels fixed options ys → xs.length ≤ ys.length
    | .unavailable => ¬ feasible []
    | .conflict core => core.Sublist labels ∧ core ≠ [] ∧ ¬ feasible labels ∧ ¬ feasible core ∧
        ∀ ls, ls.Sublist core → ls.length < core.length → feasible ls := by
  let test := fun ls => plan.canChooseCuesWithPools through pool ls fixed options
  let feasible := fun ls => ∃ xs, plan.FitsPools through pool ls fixed options xs
  have check (ls) : test ls ↔ feasible ls := plan.canChooseCuesWithPools_iff through pool ls fixed options
  have down : ∀ {a b}, b.Sublist a → feasible a → feasible b := by
    rintro a b sub ⟨xs,m,pass,safe⟩
    exact ⟨xs,m,pass,fun l hl => safe l (sub.subset hl)⟩
  have h := plan.choice_spec through pool labels fixed options
  unfold diagnosePools
  dsimp only
  cases hit : plan.chooseCues? through (labels.map pool) fixed options <;> rw [hit] at h
  · by_cases base : test []
    · rw [ite_eq_left base]
      obtain ⟨sub,no,smaller⟩ := Assignment.isolate_spec test feasible check down labels h
      exact ⟨sub,fun empty => no (empty.symm ▸ (check []).mp base),h,no,smaller⟩
    · rw [ite_eq_right base]
      exact fun ok => base ((check []).mpr ok)
  · exact h

variable [DecidableEq L]

/-- Drop one label from the reported core and locate its first overload on a
shortest choice that meets every remaining limit in the core. Return none for an absent label. -/
def poolWitness? (label : L) :=
  if label ∈ labels then do
    let xs ← plan.chooseCues? through ((labels.erase label).map pool) fixed options
    let tick ← (pool label).firstOverload? (fixed ++ xs)
    return (xs,tick)
  else none

theorem poolWitness_spec (core : List L)
    (result : plan.diagnosePools through pool labels fixed options = .conflict core)
    (label : L) (mem : label ∈ core) :
    match plan.poolWitness? through pool core fixed options label with
    | none => False
    | some (xs,t) =>
        plan.FitsPools through pool (core.erase label) fixed options xs ∧
        (∀ ys, plan.FitsPools through pool (core.erase label) fixed options ys →
          xs.length ≤ ys.length) ∧
        (pool label).capacity.limit < (pool label).loadAt (fixed ++ xs) t ∧
        ∀ u < t, (pool label).loadAt (fixed ++ xs) u ≤ (pool label).capacity.limit := by
  have spec := plan.diagnosePools_spec through pool labels fixed options
  dsimp only at spec
  rw [result] at spec
  obtain ⟨_,_,_,bad,smaller⟩ := spec
  have lt : (core.erase label).length < core.length := by
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  have choice := plan.choice_spec through pool (core.erase label) fixed options
  rw [poolWitness?,ite_eq_left mem]
  cases hit : plan.chooseCues? through ((core.erase label).map pool) fixed options with
  | none =>
    rw [hit] at choice
    exact False.elim (choice (smaller _ List.erase_sublist lt))
  | some xs =>
    rw [hit] at choice
    obtain ⟨valid,best⟩ := choice
    have over := (pool label).firstOverload_spec (fixed ++ xs)
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases eq : (pool label).firstOverload? (fixed ++ xs) with
    | none =>
      rw [eq] at over
      apply False.elim
      apply bad
      refine ⟨xs,valid.1,valid.2.1,?_⟩
      intro l hl
      by_cases same : l = label
      · exact same.symm ▸ over
      · exact valid.2.2 l ((List.mem_erase_of_ne same).mpr hl)
    | some t =>
      rw [eq] at over
      exact ⟨valid,best,over⟩

end Gamelib.CuePlan
