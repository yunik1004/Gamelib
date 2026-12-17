import Gamelib.Core.Foundation.Sum
import Gamelib.Time.Spacetime.Order
import Gamelib.Presentation.Animation
import Gamelib.Time.CycleIndices
import Gamelib.Presentation.Markers.Order

namespace Gamelib.Animation.Clip
variable {P E : Type} (c : Clip P)

/-- Validate every local marker once. On failure report all out-of-range entries. -/
def markers (xs : Timeline Nat E) :
    Except (Timeline Nat E) (Timeline (Fin c.duration) E) :=
  if h : ∀ x ∈ xs, x.atTime < c.duration then
    .ok (xs.attach.map fun x => ⟨⟨x.val.atTime,h x.val x.property⟩,x.val.event⟩)
  else .error (xs.filter fun x => c.duration ≤ x.atTime)

theorem markers_spec (xs : Timeline Nat E) :
    match c.markers xs with
    | .ok ms => (∀ x ∈ xs, x.atTime < c.duration) ∧
        ms.map (fun x => Timed.mk x.atTime.val x.event) = xs
    | .error bad => bad ≠ [] ∧ bad = xs.filter fun x => c.duration ≤ x.atTime := by
  unfold markers
  by_cases h : ∀ x ∈ xs, x.atTime < c.duration
  · rw [dite_eq_left h]
    exact ⟨h,by simp [List.map_map,Function.comp_def]⟩
  · rw [dite_eq_right h]
    refine ⟨fun empty => h ?_,rfl⟩
    simpa [List.filter_eq_nil_iff] using empty

end Gamelib.Animation.Clip

namespace Gamelib.Animation.Layer
variable {J E : Type} (l : Layer J)

private def endTick :=
  let stop := min l.slot.stop (l.cut.getD l.slot.stop)
  if l.looping then stop else min stop (l.slot.start+l.clip.duration)

private theorem at_marker (t : Nat) (k : Fin l.clip.duration) :
    l.localTick t = some k ↔ t < l.endTick ∧
      ∃ i : Nat, t = l.slot.start + k.val + i*l.clip.duration := by
  let d := l.clip.duration
  have small := k.isLt
  have phase : (∃ i : Nat, t = l.slot.start + k.val + i*d) ↔
      l.slot.start ≤ t ∧ (t-l.slot.start)%d = k.val := by
    constructor
    · rintro ⟨i,rfl⟩
      rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt small]
      exact ⟨by omega,rfl⟩
    · rintro ⟨le,h⟩
      refine ⟨(t-l.slot.start)/d,?_⟩
      have eq := Nat.mod_add_div (t-l.slot.start) d
      rw [Nat.mul_comm d] at eq
      omega
  rw [phase]
  have once (h : t < l.slot.start + d) : (t-l.slot.start)%d = t-l.slot.start :=
    Nat.mod_eq_of_lt (by have := l.clip.positive; unfold d at *; omega)
  simp only [localTick,endTick,Window.active,Bool.and_eq_true,decide_eq_true_eq]
  cases l.cut <;> cases l.looping <;>
    simp [Fin.ext_iff] <;> grind

/-- Emit one local marker during the half-open global interval. A cut excludes its own tick. -/
def markerEvents (m : Timed (Fin l.clip.duration) E) (start stop : Nat) : Timeline Nat E :=
  let last := min stop l.endTick
  if h : start < last then
    let c : Cycle := ⟨l.slot.start + m.atTime.val,l.clip.duration,l.clip.positive⟩
    (c.indices ⟨start,last,h⟩).map fun i => ⟨c.due i,m.event⟩
  else []

/-- Count one local marker in global ticks [start, stop) without expanding the loop. -/
def markerCount (k : Fin l.clip.duration) (start stop : Nat) :=
  let last := min stop l.endTick
  if start < last then
    let c : Cycle := ⟨l.slot.start + k.val,l.clip.duration,l.clip.positive⟩
    c.before last - c.before start
  else 0

theorem markerEvents_length (m : Timed (Fin l.clip.duration) E) (start stop : Nat) :
    (l.markerEvents m start stop).length = l.markerCount m.atTime start stop := by
  unfold markerEvents markerCount
  by_cases h : start < min stop l.endTick <;> simp [h,Cycle.indices]

theorem markerEvents_at (m : Timed (Fin l.clip.duration) E) (start stop t : Nat) :
    (l.markerEvents m start stop).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop ∧ l.localTick t = some m.atTime then [⟨t,m.event⟩] else [] := by
  classical
  simp only [at_marker]
  unfold markerEvents
  dsimp only
  split
  · rename_i h
    let c : Cycle := ⟨l.slot.start + m.atTime.val,l.clip.duration,l.clip.positive⟩
    let w : Window := ⟨start,min stop l.endTick,h⟩
    rw [List.filter_map]
    simp only [Function.comp_def,Cycle.filter_due]
    have eq : (w.active t ∧ ∃ i, t = c.due i) ↔
        start ≤ t ∧ t < stop ∧ t < l.endTick ∧
          ∃ i, t = l.slot.start + m.atTime.val + i*l.clip.duration := by
      simp [w,Window.active,c,Cycle.due,and_assoc,
        show t < min stop l.endTick ↔ t < stop ∧ t < l.endTick by omega]
    split
    · rename_i yes
      rw [ite_eq_left (eq.mp yes)]
      obtain ⟨_,i,hit⟩ := yes
      have due : c.due (c.before t) = t := by
        rw [Cycle.before_eq_of_due c t i hit]
        exact hit.symm
      exact congrArg (fun x => [Timed.mk x m.event]) due
    · rename_i no
      rw [ite_eq_right (mt eq.mpr no)]
      rfl
  · simp only [List.filter_nil]
    rw [ite_eq_right (by intro bad; omega)]

/-- Emit markers in [start, stop) in global tick order. Ties retain declaration
order. A cut suppresses its own tick. Pose masks and weight do not gate events. -/
def events (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat) : Timeline Nat E :=
  (markers.flatMap (l.markerEvents · start stop)).mergeSort Timed.noLater

/-- Count all emissions, including simultaneous and duplicate declarations.
The work depends on the number of markers, independent of the number of repeats. -/
def eventCount (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat) :=
  sumBy (fun m => l.markerCount m.atTime start stop) markers

theorem events_length (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat) :
    (l.events markers start stop).length = l.eventCount markers start stop := by
  simp [events,eventCount,List.length_flatMap,markerEvents_length]

theorem events_ordered (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat) :
    (l.events markers start stop).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  Timed.sort_ordered _

theorem events_at (markers : Timeline (Fin l.clip.duration) E) (start stop t : Nat) :
    (l.events markers start stop).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop then
        (markers.filter fun m => l.localTick t == some m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  apply Timed.filter_emissions markers (l.markerEvents · start stop) start stop t (fun k => l.localTick t == some k)
  intro m
  simp only [markerEvents_at,beq_iff_eq]

theorem events_inside (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat)
    (x : Timed Nat E) (m : x ∈ l.events markers start stop) :
    start ≤ x.atTime ∧ x.atTime < stop := by
  have atX : x ∈ (l.events markers start stop).filter (·.atTime == x.atTime) := by simp [m]
  rw [events_at] at atX
  split at atX
  · assumption
  · contradiction

/-- Adjacent playback updates neither lose nor repeat boundary markers. -/
theorem events_append (markers : Timeline (Fin l.clip.duration) E) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    l.events markers a b ++ l.events markers b c = l.events markers a c := by
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨l.events_ordered ..,
    l.events_ordered ..,?_⟩) (l.events_ordered ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (l.events_inside _ _ _ _ mx).2) (l.events_inside _ _ _ _ my).1
  · intro t
    rw [List.filter_append,events_at,events_at,events_at]
    split <;> split <;> split <;> simp <;> omega

/-- Counts add across adjacent updates, including empty ones. -/
theorem eventCount_add (markers : Timeline (Fin l.clip.duration) E) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    l.eventCount markers a b + l.eventCount markers b c = l.eventCount markers a c := by
  simpa only [List.length_append, events_length] using
    congrArg List.length (l.events_append markers a b c ab bc)

end Gamelib.Animation.Layer
