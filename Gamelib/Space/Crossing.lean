import Gamelib.Core.StableSort
import Gamelib.Space.Crossing.Basic
import Gamelib.Time.Spacetime.Basic

/-! Collect directed crossings within one linear movement step. -/

namespace Gamelib.Crossing

/-- Signed distances from the trigger at the start and end of a step.
Orient each trigger so forward travel increases the distance. Lower priority
numbers go first when two events occur at the same fraction of the step. -/
structure Trigger (E : Type) where
  event : E
  before : Rat
  after : Rat
  priority : Nat := 0
  deriving Repr, DecidableEq

variable {E : Type} (mode : Crossing)

/-- An optional collision time excludes events at or after that fraction.
Distances and cutoff fractions are exact. No tolerance is applied. -/
def hit? (cutoff : Option Rat) (x : Trigger E) : Option (Timed Rat (Nat × E)) := do
  let t ← mode.fraction? x.before x.after
  if cutoff.all (t < ·) then some ⟨t,x.priority,x.event⟩ else none

private def precedes (a b : Timed Rat (Nat × E)) :=
  decide (a.atTime < b.atTime ∨ (a.atTime = b.atTime ∧ a.event.1 ≤ b.event.1))

private theorem trans (a b c : Timed Rat (Nat × E)) :
    precedes a b → precedes b c → precedes a c := by
  simp only [precedes,decide_eq_true_eq]
  grind

private theorem total (a b : Timed Rat (Nat × E)) :
    (precedes a b || precedes b a) = true := by
  simp only [Bool.or_eq_true,precedes,decide_eq_true_eq]
  grind

/-- Keep priorities in the result for inspecting simultaneous crossings.
Equal times and equal priorities retain input order, including duplicates. -/
def ranked (triggers : List (Trigger E)) (cutoff : Option Rat := none) :
    Timeline Rat (Nat × E) :=
  (triggers.filterMap (mode.hit? cutoff)).mergeSort precedes

/-- Return events in travel order. A missing cutoff allows an arrival at
the end of the step in reach mode. A cutoff of one excludes that arrival. -/
def sweep (triggers : List (Trigger E)) (cutoff : Option Rat := none) : Timeline Rat E :=
  (mode.ranked triggers cutoff).map fun x => ⟨x.atTime,x.event.2⟩

variable (triggers : List (Trigger E)) (cutoff : Option Rat)

theorem ranked_perm :
    (mode.ranked triggers cutoff).Perm (triggers.filterMap (mode.hit? cutoff)) :=
  List.mergeSort_perm _ _

theorem ranked_ordered :
    (mode.ranked triggers cutoff).Pairwise (fun a b =>
      a.atTime < b.atTime ∨ (a.atTime = b.atTime ∧ a.event.1 ≤ b.event.1)) := by
  simpa only [ranked,precedes,decide_eq_true_eq] using
    (List.pairwise_mergeSort trans total (triggers.filterMap (mode.hit? cutoff)))

theorem sweep_ordered :
    (mode.sweep triggers cutoff).Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  rw [sweep,List.pairwise_map]
  apply List.Pairwise.imp _ (mode.ranked_ordered triggers cutoff)
  intro a b h
  change a.atTime ≤ b.atTime
  grind

theorem mem_sweep_iff (y : Timed Rat E) :
    y ∈ mode.sweep triggers cutoff ↔
      (∃ x ∈ triggers, mode.fraction? x.before x.after = some y.atTime ∧ x.event = y.event) ∧
      ∀ stop, cutoff = some stop → y.atTime < stop := by
  simp only [sweep,List.mem_map,ranked,List.mem_mergeSort,List.mem_filterMap]
  constructor
  · rintro ⟨z,⟨x,hx,hit⟩,rfl⟩
    unfold hit? at hit
    cases eq : mode.fraction? x.before x.after with
    | none => simp [eq] at hit
    | some t =>
      simp only [eq] at hit
      by_cases live : cutoff.all (t < ·)
      · simp [live] at hit
        subst z
        exact ⟨⟨x,hx,eq,rfl⟩,by simpa [Option.all_eq_true] using live⟩
      · simp [live] at hit
  · rintro ⟨⟨x,hx,eq,same⟩,live⟩
    have keep : cutoff.all (y.atTime < ·) := by simpa [Option.all_eq_true] using live
    exact ⟨⟨y.atTime,x.priority,x.event⟩,⟨x,hx,by simp [hit?,eq,keep]⟩,by simp [same]⟩

/-- At a fixed time and priority, the result is exactly the matching input
subsequence. This includes every copy of a repeated trigger. -/
theorem ranked_ties (t : Rat) (priority : Nat) :
    let tied := fun x : Timed Rat (Nat × E) => x.atTime == t && x.event.1 == priority
    (mode.ranked triggers cutoff).filter tied =
      (triggers.filterMap (mode.hit? cutoff)).filter tied := by
  dsimp only [ranked]
  rw [filter_mergeSort trans total]
  apply List.mergeSort_of_pairwise
  generalize triggers.filterMap (mode.hit? cutoff) = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_,ih⟩
      obtain ⟨_,same⟩ := List.mem_filter.mp hy
      simp [precedes] at *
      grind
    · exact ih

/-- A collision removes simultaneous and later events without changing
the order or multiplicity of earlier events. -/
theorem sweep_cutoff (stop : Rat) :
    mode.sweep triggers (some stop) =
      (mode.sweep triggers).filter (fun x => x.atTime < stop) := by
  simp only [sweep,ranked,List.filter_map,filter_mergeSort trans total,List.filter_filterMap]
  have eq : mode.hit? (E := E) (some stop) = fun x =>
      (mode.hit? none x).filter (fun y => y.atTime < stop) := by
    funext x
    cases h : mode.fraction? x.before x.after with
    | none => simp [hit?,h]
    | some t => by_cases lt : t < stop <;> simp [hit?,h,Option.filter,lt]
  rw [eq]
  rfl

end Gamelib.Crossing
