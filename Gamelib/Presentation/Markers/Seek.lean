import Gamelib.Core.Threshold.Basic
import Gamelib.Presentation.Markers.Layer

/-! Seek animation events without expanding preceding loop iterations. -/

namespace Gamelib.Animation.Layer

variable {J E : Type} (l : Layer J) (markers : Timeline (Fin l.clip.duration) E)
  (start stop index : Nat)

private def selectMarker? {n : Nat} (tick : Fin n) (i : Nat) :
    Timeline (Fin n) E → Option (Timed (Fin n) E)
  | [] => none
  | m :: rest =>
    if tick == m.atTime then
      match i with
      | 0 => some m
      | j+1 => selectMarker? tick j rest
    else selectMarker? tick i rest

private theorem selectMarker?_eq {n : Nat} (tick : Option (Fin n)) (i : Nat)
    (xs : Timeline (Fin n) E) :
    tick.bind (fun k => selectMarker? k i xs) = (xs.filter fun m => tick == some m.atTime)[i]? := by
  cases tick with
  | none => rw [List.filter_eq_nil_iff.mpr (by simp)]; simp
  | some k =>
    simp
    induction xs generalizing i with
    | nil => simp [selectMarker?]
    | cons m rest ih =>
      cases h : k == m.atTime <;> cases i <;> simp [selectMarker?,h,ih]

private def afterIndex :=
  Threshold.leastFrom (fun b => index < l.eventCount markers start b) (start+1) stop

/-- Select the zero-based emission in global ticks [start, stop). Equal ticks
follow marker declaration order, including duplicates. Return none for an
out-of-range index. Binary search counts emissions in successive prefixes,
then scans declarations up to the requested match at the selected tick. -/
def eventAt? : Option (Timed Nat E) :=
  if index < l.eventCount markers start stop then
    let last := l.afterIndex markers start stop index
    let t := last - 1
    let offset := index - l.eventCount markers start t
    ((l.localTick t).bind fun k => selectMarker? k offset markers).map fun m => ⟨t,m.event⟩
  else none

private theorem count_lower (hit : index < l.eventCount markers start stop) :
    start + 1 ≤ stop := by
  rw [← events_length] at hit
  have mem := List.getElem_mem hit
  obtain ⟨lo,hi⟩ := l.events_inside markers start stop _ mem
  omega

private theorem afterIndex_spec (hit : index < l.eventCount markers start stop) :
    let last := l.afterIndex markers start stop index
    index < l.eventCount markers start last ∧
      ∀ b, index < l.eventCount markers start b → last ≤ b := by
  apply Threshold.leastFrom_spec _ (fun b => index < l.eventCount markers start b)
    (fun _ => decide_eq_true_iff) _ _ _ hit (fun b => l.count_lower markers start b index)
  intro a b ha ab
  have lo := l.count_lower markers start a index ha
  rw [← l.eventCount_add markers start a b (by omega) ab]
  omega

private theorem tick_events (t : Nat) :
    l.events markers t (t+1) =
      (markers.filter fun m => l.localTick t == some m.atTime).map fun m => ⟨t,m.event⟩ := by
  have same := l.events_at markers t (t+1) t
  rw [List.filter_eq_self.mpr,ite_eq_left (by omega)] at same
  · exact same
  · intro x mem
    have := l.events_inside markers t (t+1) x mem
    exact beq_iff_eq.mpr (by omega)

/-- Seeking returns exactly the same event as indexing the full playback timeline. -/
theorem eventAt?_eq :
    l.eventAt? markers start stop index = (l.events markers start stop)[index]? := by
  unfold eventAt?
  split
  · rename_i hit
    let last := l.afterIndex markers start stop index
    have spec := l.afterIndex_spec markers start stop index hit
    let t := last - 1
    have lo := l.count_lower markers start last index spec.1
    have le := spec.2 stop hit
    have before : (l.events markers start t).length ≤ index := by
      rw [events_length]
      exact Nat.le_of_not_gt fun h => by have := spec.2 t h; omega
    have through : index < (l.events markers start last).length := by
      rw [events_length]
      exact spec.1
    rw [← l.events_append markers start last stop (by omega) le,
      List.getElem?_append_left through,← l.events_append markers start t last (by omega) (by omega),
      List.getElem?_append_right before,events_length]
    have next : last = t+1 := by omega
    conv => rhs; rw [next,tick_events,List.getElem?_map,← selectMarker?_eq]
  · rename_i miss
    exact (List.getElem?_eq_none (by rw [events_length]; omega)).symm

variable (offset limit : Nat)

/-- Read up to `limit` emissions after skipping `offset` in [start, stop).
Use binary search to restrict playback to the selected ticks. A slice can
start or end inside a group of simultaneous markers. -/
def eventSlice : Timeline Nat E :=
  if limit = 0 then [] else
  let total := l.eventCount markers start stop
  if offset < total then
    let a := l.afterIndex markers start stop offset - 1
    let b := if offset + limit < total then
        l.afterIndex markers start stop (offset + limit - 1)
      else stop
    ((l.events markers a b).drop (offset - l.eventCount markers start a)).take limit
  else []

private theorem trimEnd (b : Nat) (lo : start ≤ b) (hi : b ≤ stop)
    (enough : offset + limit ≤ l.eventCount markers start b) :
    ((l.events markers start stop).drop offset).take limit =
      ((l.events markers start b).drop offset).take limit := by
  rw [← l.events_append markers start b stop lo hi, List.drop_append_of_le_length,
    List.take_append_of_le_length]
  · rw [List.length_drop,events_length]; omega
  · rw [events_length]; omega

/-- Slicing preserves the complete timeline's order and truncates at its end. -/
theorem eventSlice_eq :
    l.eventSlice markers start stop offset limit =
      ((l.events markers start stop).drop offset).take limit := by
  unfold eventSlice
  split
  · rename_i zero
    simp [zero]
  rename_i positive
  dsimp only
  split
  · rename_i hit
    let a := l.afterIndex markers start stop offset - 1
    have first := l.afterIndex_spec markers start stop offset hit
    have startBound := l.count_lower markers start _ offset first.1
    have lo : start ≤ a := by
      omega
    have before : (l.events markers start a).length ≤ offset := by
      rw [events_length]
      exact Nat.le_of_not_gt fun h => by have := first.2 a h; omega
    have trim (b : Nat) (le : a ≤ b) :
        (l.events markers start b).drop offset =
          (l.events markers a b).drop (offset - l.eventCount markers start a) := by
      rw [← l.events_append markers start a b lo le,List.drop_append,
        List.drop_eq_nil_of_le before,List.nil_append,events_length]
    split
    · rename_i small
      let b := l.afterIndex markers start stop (offset + limit - 1)
      have last := l.afterIndex_spec markers start stop (offset + limit - 1) (by omega)
      have hi : b ≤ stop := last.2 stop (by omega)
      have through : offset + limit - 1 < l.eventCount markers start b := last.1
      have enough : offset + limit ≤ l.eventCount markers start b := by omega
      have le : a ≤ b := by
        have := first.2 b (by omega)
        omega
      rw [l.trimEnd markers start stop offset limit b (by omega) hi enough,trim b le]
    · have := first.2 stop hit
      rw [trim stop (by omega)]
  · rename_i miss
    rw [List.drop_eq_nil_of_le (by rw [events_length]; omega),List.take_nil]

end Gamelib.Animation.Layer
