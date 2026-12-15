import Gamelib.Core.Threshold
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

end Gamelib.InputCue
