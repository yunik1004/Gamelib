import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Prefix
import Gamelib.Core.Threshold.Basic
import Gamelib.Core.Threshold.Prefix
import Gamelib.Interaction.TapPlan.Spaced

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K]

variable (timing : K → Timing)

private def extendRest : InputCue K → InputCue K
  | .press p => .press p
  | .rest k s =>
    .rest k ⟨s.first - (timing k).hold,s.last,Nat.le_trans (Nat.sub_le ..) s.ordered⟩

omit [DecidableEq K] in
private theorem matches_extended (cs : List (InputCue K)) (xs : Timeline Nat K) :
    Matches (cs.map (extendRest timing)) xs ↔ Matches cs xs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | rest => exact ih xs
    | press => cases xs <;> simp only [List.map_cons,extendRest,Matches,ih]

omit [DecidableEq K] in
private theorem held_iff (cs : List (InputCue K)) (xs : Timeline Nat K) :
    HeldFits timing cs xs ↔ Fits (cs.map (extendRest timing)) xs ∧
      Spaced (fun k => (timing k).spacing) xs := by
  rw [HeldFits,Fits,matches_extended]
  constructor
  · rintro ⟨ok,sep,safe⟩
    refine ⟨⟨ok,?_⟩,sep⟩
    intro x m s row
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp row
    cases c with
    | press => contradiction
    | rest k r =>
      simp only [extendRest,rest.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have := safe x m r mem
      simp only [Interval.contains]
      omega
  · rintro ⟨⟨ok,safe⟩,sep⟩
    refine ⟨ok,sep,?_⟩
    intro x m s row
    have h := safe x m _ (List.mem_map_of_mem (f := extendRest timing) row)
    simp only [Interval.contains] at h
    omega

/-- Choose down times for taps held for the minimum duration on each key. -/
def planHeld (cs : List (InputCue K)) :=
  planSpaced (fun k => (timing k).spacing) (cs.map (extendRest timing))

theorem planHeld_spec (cs : List (InputCue K)) :
    match planHeld timing cs with
    | some xs => HeldFits timing cs xs
    | none => ∀ xs, ¬HeldFits timing cs xs := by
  have h := planSpaced_spec (fun k => (timing k).spacing) (cs.map (extendRest timing))
  unfold planHeld
  cases eq : planSpaced (fun k => (timing k).spacing) (cs.map (extendRest timing)) <;> rw [eq] at h
  · intro xs ok
    obtain ⟨valid,sep⟩ := (held_iff timing cs xs).mp ok
    exact h xs valid sep
  · exact (held_iff timing cs _).mpr h

theorem planHeld_iff (cs : List (InputCue K)) :
    (planHeld timing cs).isSome ↔ ∃ xs, HeldFits timing cs xs := by
  simp only [planHeld,planSpaced_iff,held_iff]

/-- Largest common minimum hold through the cap, retaining recovery and gap rules. -/
def greatestHold (cs : List (InputCue K)) (cap : Nat) : Option Nat :=
  Threshold.greatest? (fun n => (planHeld (holdAtLeast timing n) cs).isSome) cap

theorem greatestHold_spec (cs : List (InputCue K)) (cap : Nat) :
    let feasible := fun n => ∃ xs, HeldFits (holdAtLeast timing n) cs xs
    match greatestHold timing cs cap with
    | none => ∀ n, n ≤ cap → ¬feasible n
    | some n => feasible n ∧ n ≤ cap ∧ ∀ k, k ≤ cap → feasible k → k ≤ n := by
  apply Threshold.greatest_spec _ _ (fun n => planHeld_iff (holdAtLeast timing n) cs)
  rintro a b ⟨xs,ok⟩ le
  refine ⟨xs,ok.relax ?_ ?_⟩
  · intro k
    simp only [holdAtLeast]
    omega
  · intro k
    simp only [holdAtLeast,Timing.spacing]
    omega

theorem planHeld_fits {timing : K → Timing} {cs : List (InputCue K)} {xs : Timeline Nat K}
    (ok : planHeld timing cs = some xs) : HeldFits timing cs xs := by
  have spec := planHeld_spec timing cs
  rw [ok] at spec
  exact spec

/-- On failure, return the first zero-based row whose inclusion makes
the prefix infeasible. Later rests can invalidate earlier presses. -/
def planHeldChecked (cs : List (InputCue K)) : Except Nat (Timeline Nat K) :=
  Threshold.checkPrefixes (planHeld timing) cs

theorem planHeldChecked_toOption (cs : List (InputCue K)) :
    (planHeldChecked timing cs).toOption = planHeld timing cs :=
  Threshold.checkPrefixes_toOption _ _

theorem planHeldChecked_spec (cs : List (InputCue K)) :
    match planHeldChecked timing cs with
    | .ok xs => HeldFits timing cs xs
    | .error i => i < cs.length ∧
        ∀ n, (∃ ys, HeldFits timing (cs.take n) ys) ↔ n ≤ i := by
  have result := Threshold.checkPrefixes_spec (planHeld timing) cs (HeldFits timing) ?_ ?_ ?_
  · unfold planHeldChecked
    cases h : Threshold.checkPrefixes (planHeld timing) cs <;> rw [h] at result <;> exact result
  · intro rows
    have spec := planHeld_spec timing rows
    cases h : planHeld timing rows <;> rw [h] at spec <;> exact spec
  · exact ⟨[],by simp [HeldFits,Matches,Spaced]⟩
  · intro rows xs ok n
    obtain ⟨ys,_,fit⟩ := ok.sublist (List.take_sublist n rows)
    exact ⟨ys,fit⟩

/-- With zero hold and recovery, only the per-key gap affects planning. -/
theorem planHeld_gap (gap : K → Nat) :
    planHeld (fun k => { gap := gap k }) = planSpaced gap := by
  have unchanged : extendRest (fun k => { gap := gap k }) = id := by
    funext row
    cases row <;> rfl
  funext rows
  simp [planHeld,unchanged,Timing.spacing]

/-- With zero hold and recovery the checked planners agree on every tap
and on the index of the first blocking row. -/
theorem planHeldChecked_gap (gap : K → Nat) (cs : List (InputCue K)) :
    planHeldChecked (fun k => { gap := gap k }) cs = planSpacedChecked gap cs := by
  rw [planHeldChecked,planHeld_gap,planSpacedChecked]

omit [DecidableEq K] in
private theorem heldFeasible_sublist {rows subrows : List (InputCue K)}
    (sub : subrows.Sublist rows) (ok : ∃ xs, HeldFits timing rows xs) :
    ∃ xs, HeldFits timing subrows xs := by
  obtain ⟨xs,fit⟩ := ok
  obtain ⟨ys,_,valid⟩ := fit.sublist sub
  exact ⟨ys,valid⟩

/-- Isolate a failing subsequence of the first unplayable prefix. The result
lists original row indices in increasing order, ending at the blocking row. -/
def heldConflict? (cs : List (InputCue K)) : Option (List Nat) :=
  Assignment.prefixConflict? (planHeld timing) cs

theorem heldConflict_spec (cs : List (InputCue K)) :
    let playable := fun ids : List Nat =>
      ∃ xs, HeldFits timing (ids.filterMap fun j => cs[j]?) xs
    match heldConflict? timing cs with
    | none => ∃ xs, HeldFits timing cs xs
    | some ids =>
      (∃ i pre, planHeldChecked timing cs = .error i ∧ ids = pre ++ [i] ∧
        pre.Sublist (List.range i)) ∧
      ¬ playable ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → playable ys := by
  have result := Assignment.prefixConflict_spec (planHeld timing) cs
    (fun rows => ∃ xs, HeldFits timing rows xs) (planHeld_iff timing)
    ⟨[],by simp [HeldFits,Matches,Spaced]⟩ (heldFeasible_sublist timing)
  unfold heldConflict?
  cases h : Assignment.prefixConflict? (planHeld timing) cs <;> rw [h] at result <;> exact result

/-- For an unplayable chart, list every single row whose removal allows
a full plan. Return none if the original chart is already playable. -/
def heldRepairs? (cs : List (InputCue K)) : Option (List Nat) :=
  Assignment.singleRepairs? (planHeld timing) cs

theorem heldRepairs_spec (cs : List (InputCue K)) :
    match heldRepairs? timing cs with
    | none => ∃ xs, HeldFits timing cs xs
    | some ids => (¬∃ xs, HeldFits timing cs xs) ∧ ids.Sublist (List.range cs.length) ∧
        ∀ i, i ∈ ids ↔ i < cs.length ∧ ∃ xs, HeldFits timing (cs.eraseIdx i) xs := by
  have result := Assignment.singleRepairs_spec (planHeld timing) cs
    (fun rows => ∃ xs, HeldFits timing rows xs) (planHeld_iff timing)
    ⟨[],by simp [HeldFits,Matches,Spaced]⟩ (heldFeasible_sublist timing)
  unfold heldRepairs?
  cases h : Assignment.singleRepairs? (planHeld timing) cs <;> rw [h] at result <;> exact result

end Gamelib.InputCue
