import Gamelib.Space.Rect
import Gamelib.Time.Schedule.Window
import Gamelib.Time.Spacetime.Basic
import Gamelib.Time.Settings.Basic
import Gamelib.Time.PlaybackRate
import Gamelib.Core.Grouping.Distinct

namespace Gamelib

/-- Straight motion on integer pixels. The start and stop ticks show the
two endpoints. Hold each endpoint outside the movement interval. -/
structure PixelSlide where
  slot : Window
  origin : Point2
  destination : Point2
  deriving Repr

namespace PixelSlide
variable (s : PixelSlide)

private def duration := s.slot.stop - s.slot.start
private theorem positive : 0 < s.duration := Nat.sub_pos_of_lt s.slot.ordered

private def travel (d t : Nat) := min d ((t-s.slot.start)*d / s.duration)

private def axis (a b t : Nat) :=
  if a ≤ b then a + s.travel (b-a) t else a - s.travel (a-b) t

/-- Round displacement down independently on each axis, toward the origin. -/
def position (t : Nat) : Point2 :=
  (s.axis s.origin.1 s.destination.1 t,s.axis s.origin.2 s.destination.2 t)

theorem position_before {t : Nat} (h : t ≤ s.slot.start) : s.position t = s.origin := by
  simp [position,axis,travel,Nat.sub_eq_zero_of_le h]

theorem position_after {t : Nat} (h : s.slot.stop ≤ t) : s.position t = s.destination := by
  have done (d) : s.travel d t = d := by
    unfold travel
    apply Nat.min_eq_left
    rw [Nat.le_div_iff_mul_le s.positive,Nat.mul_comm d]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _)
  apply Prod.ext <;> simp only [position,axis,done] <;> split <;> omega

private def cuts (d : Nat) :=
  if hd : 0 < d then
    let rate : PlaybackRate := ⟨d,s.duration,hd,s.positive⟩
    (List.range' 1 (min s.duration d)).map fun k =>
      s.slot.start + if s.duration ≤ d then k else rate.due k
  else []

private theorem travel_stable (d t : Nat) (miss : t+1 ∉ s.cuts d) :
    s.travel d (t+1) = s.travel d t := by
  by_cases hd : 0 < d
  · let rate : PlaybackRate := ⟨d,s.duration,hd,s.positive⟩
    have atTick (k u : Nat) (pos : 0 < k) (le : k ≤ d) :
        k ≤ s.travel d u ↔ s.slot.start + rate.due k ≤ u := by
      have due : 0 < rate.due k := by
        have := rate.due_le_iff k 0
        simp [PlaybackRate.sourceAt] at this
        omega
      rw [travel,Nat.le_min]
      have eq : rate.due k ≤ u-s.slot.start ↔ k ≤ (u-s.slot.start)*d / s.duration :=
        rate.due_le_iff k _
      omega
    have last : rate.due d ≤ s.duration := by
      rw [rate.due_le_iff]
      change d ≤ s.duration * d / s.duration
      simp [Nat.mul_div_cancel_left _ s.positive]
    have stable (k : Nat) : k ≤ s.travel d (t+1) ↔ k ≤ s.travel d t := by
      by_cases hk : 0 < k ∧ k ≤ d
      · rw [atTick k _ hk.1 hk.2,atTick k _ hk.1 hk.2]
        have bound : rate.due k ≤ s.duration :=
          (rate.due_le_iff ..).mpr (Nat.le_trans hk.2 ((rate.due_le_iff ..).mp last))
        have pos : 0 < rate.due k := by
          have := rate.due_le_iff k 0
          simp [PlaybackRate.sourceAt] at this
          omega
        suffices s.slot.start + rate.due k ≠ t+1 by omega
        intro eq
        apply miss
        rw [cuts,dite_eq_left hd]
        apply List.mem_map.mpr
        by_cases fast : s.duration ≤ d
        · exact ⟨rate.due k,List.mem_range'.mpr ⟨rate.due k-1,by omega,by omega⟩,by simp [fast,eq]⟩
        · exact ⟨k,List.mem_range'.mpr ⟨k-1,by omega,by omega⟩,by simp [fast]; exact eq⟩
      · by_cases zero : k = 0
        · simp [zero]
        · simp [travel,Nat.le_min,show ¬ k ≤ d by omega]
    exact Nat.le_antisymm ((stable _).mp (Nat.le_refl _)) ((stable _).mpr (Nat.le_refl _))
  · simp [travel,Nat.eq_zero_of_not_pos hd]

private def candidates :=
  s.cuts (s.origin.1-s.destination.1 + (s.destination.1-s.origin.1)) ++
  s.cuts (s.origin.2-s.destination.2 + (s.destination.2-s.origin.2))

private theorem stable (t : Nat) (miss : t+1 ∉ s.candidates) :
    s.position (t+1) = s.position t := by
  have axisEq (a b : Nat) (h : t+1 ∉ s.cuts (a-b+(b-a))) :
      s.axis a b (t+1) = s.axis a b t := by
    by_cases le : a ≤ b
    · simp [Nat.sub_eq_zero_of_le le] at h
      simp [axis,le,s.travel_stable _ _ h]
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le)] at h
      simp [axis,le,s.travel_stable _ _ h]
  simp only [candidates,List.mem_append,not_or] at miss
  exact Prod.ext (axisEq _ _ miss.1) (axisEq _ _ miss.2)

/-- Absolute ticks of pixel changes, merging simultaneous axis updates. -/
def ticks :=
  ((distinctFirst s.candidates).filter fun t => s.position t != s.position (t-1)).mergeSort (· ≤ ·)

theorem mem_ticks (t : Nat) : t ∈ s.ticks ↔ s.position t ≠ s.position (t-1) := by
  simp only [ticks,List.mem_mergeSort,List.mem_filter,distinctFirst_eq,List.mem_eraseDups,
    bne_iff_ne]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  cases t with
  | zero => exact (h rfl).elim
  | succ t => exact Classical.byContradiction fun miss => h (s.stable t miss)

theorem ticks_ordered : s.ticks.Pairwise (· < ·) := by
  let xs := (distinctFirst s.candidates).filter fun t => s.position t != s.position (t-1)
  have nd : xs.Nodup := (distinctFirst_nodup s.candidates).filter _
  have sorted : s.ticks.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
      (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)
  have unique : s.ticks.Nodup := (List.mergeSort_perm xs _).nodup_iff.mpr nd
  exact (sorted.and unique).imp (by simp; intros; omega)

/-- Supply the initial state as `render s.origin` when replaying these updates. -/
def changes {A : Type} (render : Point2 → A) : Timeline Nat A :=
  s.ticks.map fun t => ⟨t,render (s.position t)⟩

theorem replayTicks (pos : Nat → Point2) (ticks : List Nat)
    (mem_ticks : ∀ t, t ∈ ticks ↔ pos t ≠ pos (t-1))
    {A : Type} (render : Point2 → A) (t : Nat) :
    Timed.valueAt (render (pos 0)) (ticks.map fun k => Timed.mk k (render (pos k))) t =
      render (pos t) := by
  apply Timed.replaySamples (render (pos 0)) ticks (fun u => render (pos u))
  · intro _; rfl
  · intro u miss
    have eq := mt (mem_ticks (u+1)).mpr miss
    simp at eq
    rw [eq]

theorem replay {A : Type} (render : Point2 → A) (t : Nat) :
    Timed.valueAt (render s.origin) (s.changes render) t = render (s.position t) := by
  rw [← s.position_before (t := 0) (Nat.zero_le _)]
  exact replayTicks s.position s.ticks s.mem_ticks render t

theorem tick_bounds {t : Nat} (h : t ∈ s.ticks) : s.slot.start < t ∧ t ≤ s.slot.stop := by
  have ne := (s.mem_ticks t).mp h
  constructor
  · exact Nat.lt_of_not_ge fun le => ne ((s.position_before le).trans
      (s.position_before (by omega)).symm)
  · exact Nat.le_of_not_gt fun lt => ne ((s.position_after (by omega)).trans
      (s.position_after (by omega)).symm)

end PixelSlide
end Gamelib
