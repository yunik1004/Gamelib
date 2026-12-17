import Gamelib.Core.Foundation.Sum
import Gamelib.Time.Spacetime.Order
import Gamelib.Time.CycleIndices
import Gamelib.Time.Schedule.Cycle
import Gamelib.Time.Schedule.Loop
import Gamelib.Time.Spacetime.Basic
import Gamelib.Presentation.Markers.Order

namespace Gamelib.Window
variable {E : Type} (w : Window)

private def repeats (k : Nat) : Cycle :=
  ⟨k,w.stop - w.start,Nat.sub_pos_of_lt w.ordered⟩

private theorem repeat_iff {k : Nat} (lo : w.start ≤ k) (hi : k < w.stop) (t : Nat) :
    (∃ i, t = (w.repeats k).due i) ↔ w.loopTick t = k := by
  simp only [repeats,Cycle.due,loopTick]
  constructor
  · rintro ⟨i,rfl⟩
    rw [ite_eq_right (by omega),show k + i * (w.stop - w.start) - w.start =
      k - w.start + i * (w.stop - w.start) by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    split at h
    · omega
    refine ⟨(t-w.start)/(w.stop-w.start),?_⟩
    have eq := Nat.mod_add_div (t-w.start) (w.stop-w.start)
    rw [Nat.mul_comm (w.stop-w.start)] at eq
    omega

private def emitLoop (a b : Nat) (m : Timed Nat E) : Timeline Nat E :=
  if m.atTime < w.start then
    if a ≤ m.atTime ∧ m.atTime < b then [m] else []
  else if h : m.atTime < w.stop ∧ a < b then
    let c := w.repeats m.atTime
    (c.indices ⟨a,b,h.2⟩).map fun i => ⟨c.due i,m.event⟩
  else []

private theorem emitLoop_at (a b t : Nat) (m : Timed Nat E) :
    (w.emitLoop a b m).filter (·.atTime == t) =
      if a ≤ t ∧ t < b ∧ w.loopTick t = m.atTime then [⟨t,m.event⟩] else [] := by
  classical
  unfold emitLoop
  split
  · have eq : w.loopTick t = m.atTime ↔ m.atTime = t := by
      unfold loopTick
      split <;> omega
    simp only [eq]
    cases m
    split <;> simp_all <;> grind
  split
  · rename_i lo h
    rw [List.filter_map]
    simp only [Function.comp_def,Cycle.filter_due]
    split
    · rename_i yes
      obtain ⟨on,i,hit⟩ := yes
      have phase := (w.repeat_iff (Nat.le_of_not_gt lo) h.1 t).mp ⟨i,hit⟩
      simp [active] at on
      rw [ite_eq_left ⟨on.1,on.2,phase⟩,Cycle.before_eq_of_due _ _ _ hit]
      simp [← hit]
    · rename_i no
      rw [ite_eq_right (by
        rintro ⟨left,right,phase⟩
        exact no ⟨by simp [active,left,right],
          (w.repeat_iff (Nat.le_of_not_gt lo) h.1 t).mpr phase⟩)]
      rfl
  · have := w.loopTick_lt t
    rw [ite_eq_right (by omega)]
    rfl

/-- Read unwrapped local ticks in [a,b). Intro markers fire once. Markers
at or beyond the exclusive loop end never fire. Ties retain input order. -/
def loopEvents (markers : Timeline Nat E) (a b : Nat) : Timeline Nat E :=
  (markers.flatMap (w.emitLoop a b)).mergeSort Timed.noLater

/-- Count occurrences of one local marker in elapsed ticks [a,b) without listing repeats. -/
def loopCount (k a b : Nat) : Nat :=
  if k < w.start then
    if a ≤ k ∧ k < b then 1 else 0
  else if k < w.stop ∧ a < b then
    (w.repeats k).before b - (w.repeats k).before a
  else 0

/-- Count all intro and loop emissions without constructing the timeline. -/
def loopEventCount (markers : Timeline Nat E) (a b : Nat) :=
  sumBy (fun m => w.loopCount m.atTime a b) markers

theorem loopEvents_length (markers : Timeline Nat E) (a b : Nat) :
    (w.loopEvents markers a b).length =
      (markers.map fun m => w.loopCount m.atTime a b).sum := by
  rw [loopEvents, List.length_mergeSort, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  unfold emitLoop loopCount
  split <;> split <;> simp [Cycle.indices]

theorem loopEventCount_eq (markers : Timeline Nat E) (a b : Nat) :
    w.loopEventCount markers a b = (w.loopEvents markers a b).length :=
  (w.loopEvents_length markers a b).symm

theorem loopEvents_ordered (markers : Timeline Nat E) (a b : Nat) :
    (w.loopEvents markers a b).Pairwise (fun x y => x.atTime ≤ y.atTime) :=
  Timed.sort_ordered _

theorem loopEvents_at (markers : Timeline Nat E) (a b t : Nat) :
    (w.loopEvents markers a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then
        (markers.filter fun m => w.loopTick t == m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  apply Timed.filter_emissions markers (w.emitLoop a b) a b t (fun k => w.loopTick t == k)
  intro m
  simp only [emitLoop_at,beq_iff_eq]

theorem loopEvents_inside (markers : Timeline Nat E) (start stop : Nat)
    (x : Timed Nat E) (m : x ∈ w.loopEvents markers start stop) :
    start ≤ x.atTime ∧ x.atTime < stop := by
  have atX : x ∈ (w.loopEvents markers start stop).filter (·.atTime == x.atTime) := by simp [m]
  rw [loopEvents_at] at atX
  split at atX
  · assumption
  · contradiction

/-- Adjacent playback updates neither lose nor repeat boundary markers. -/
theorem loopEvents_append (markers : Timeline Nat E) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    w.loopEvents markers a b ++ w.loopEvents markers b c = w.loopEvents markers a c := by
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨w.loopEvents_ordered ..,
    w.loopEvents_ordered ..,?_⟩) (w.loopEvents_ordered ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (w.loopEvents_inside _ _ _ _ mx).2) (w.loopEvents_inside _ _ _ _ my).1
  · intro t
    rw [List.filter_append,loopEvents_at,loopEvents_at,loopEvents_at]
    split <;> split <;> split <;> simp <;> omega

/-- An additive measurement can visit each marker separately, without merging repeats. -/
theorem loopEvents_sum (markers : Timeline Nat E) (a b : Nat) (f : Nat → E → Nat) :
    ((w.loopEvents markers a b).map fun x => f x.atTime x.event).sum =
    (markers.map fun m =>
      ((w.loopEvents [m] a b).map fun x => f x.atTime m.event).sum).sum := by
  have unsort (ms : Timeline Nat E) (g : Timed Nat E → Nat) :
      ((w.loopEvents ms a b).map g).sum =
        ((ms.flatMap (w.emitLoop a b)).map g).sum :=
    ((List.mergeSort_perm _ Timed.noLater).map g).sum_nat
  rw [unsort]
  induction markers with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    rw [unsort]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply congrArg (· + _)
    apply congrArg List.sum
    apply List.map_congr_left
    intro x mem
    unfold emitLoop at mem
    split at mem <;> split at mem <;> simp at mem
    · subst x
      rfl
    · obtain ⟨_,_,rfl⟩ := mem
      rfl

/-- Reduce one marker's total to an intro cue or a periodic sequence. -/
theorem loopEvents_single_sum (m : Timed Nat E) (t : Nat) (f : Nat → Nat) :
    ((w.loopEvents [m] 0 (t+1)).map fun x => f x.atTime).sum =
      if m.atTime < w.start then
        if m.atTime ≤ t then f m.atTime else 0
      else if m.atTime < w.stop then
        let c : Cycle := ⟨m.atTime,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩
        ((List.range (c.before (t+1))).map fun i => f (c.due i)).sum
      else 0 := by
  unfold loopEvents
  rw [((List.mergeSort_perm _ Timed.noLater).map (fun x => f x.atTime)).sum_nat]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, emitLoop]
  by_cases introCue : m.atTime < w.start
  · by_cases due : m.atTime ≤ t <;> simp [introCue, Nat.lt_succ_iff, due]
  · by_cases inside : m.atTime < w.stop
    · have zero (c : Cycle) : c.before 0 = 0 := rfl
      simp [introCue, inside, Cycle.indices, zero, List.range_eq_range', Function.comp_def, repeats]
    · simp [introCue, inside]

/-- Counts add across adjacent updates, including the transition from intro to loop. -/
theorem loopEventCount_add (markers : Timeline Nat E) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    w.loopEventCount markers a b + w.loopEventCount markers b c = w.loopEventCount markers a c := by
  simpa only [List.length_append, ← loopEventCount_eq] using
    congrArg List.length (w.loopEvents_append markers a b c ab bc)

end Gamelib.Window
