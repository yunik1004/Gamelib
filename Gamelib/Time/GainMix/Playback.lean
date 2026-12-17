import Gamelib.Core.Foundation.Sum
import Gamelib.Time.GainMix.Peak
import Gamelib.Time.Voices.Measurement

/-! Relate indexed playback samples to gain totals computed from durations. -/

namespace Gamelib

namespace GainMix

open VoicePool
variable {T : Type} (ds : List (Voice T × Nat)) (fade : Voice T → Fade) (volume : Voice T → Rat)

open scoped Classical in
theorem total_trace {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))
    {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    (tick : Nat) :
    total (traceDurations bus bookings trace) fade volume tick =
      ((requests bus bookings).map fun v => if v ∈ snapshot trace tick then
        (fade v).scaledGain v.slot (volume v) tick else 0).sum := by
  rw [← traceDurations_order bus bookings trace,List.map_map]
  rw [total_eq]
  congr 1
  apply List.map_congr_left
  rintro ⟨v,n⟩ m
  have bound := (traceDuration_spec bus bookings trace (fun f h u lost =>
    path.source (by simp) f h u (List.mem_append_right _ lost)) m).2.1
  have := v.slot.ordered
  simp only [Function.comp_apply,path.duration_iff bus bookings m]
  by_cases active : v.slot.start ≤ tick ∧ tick < v.slot.start + n
  · exact (ite_eq_left (by omega)).trans (ite_eq_left active).symm
  · exact (ite_eq_right (by omega)).trans (ite_eq_right active).symm

end GainMix

namespace VoicePool

variable {T : Type} (fade : Voice T → Fade) (volume : Voice T → Rat)

/-- Sum scaled gains over the indexed snapshot. Nonpositive volumes contribute zero. -/
def PlaybackIndex.totalGain (idx : PlaybackIndex T) (fade : Voice T → Fade)
    (volume : Voice T → Rat) (tick : Nat) :=
  sumBy (fun v => (fade v).scaledGain v.slot (volume v) tick) (idx.snapshot tick)

private theorem sum_subset {α : Type} (xs ys : List α) (f : α → Rat)
    (nx : xs.Nodup) (ny : ys.Nodup) (sub : xs ⊆ ys) [DecidablePred (· ∈ xs)] :
    (xs.map f).sum = (ys.map fun v => if v ∈ xs then f v else 0).sum := by
  have perm : xs.Perm (ys.filter fun v => decide (v ∈ xs)) := by
    apply (List.perm_ext_iff_of_nodup nx (ny.filter _)).mpr
    intro v
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  have same := (perm.map f).foldr_eq' (f := (· + ·)) (by
    intro x _ y _ z
    rw [← Rat.add_assoc,Rat.add_comm y x,Rat.add_assoc]) 0
  rw [← List.sum_eq_foldr,← List.sum_eq_foldr] at same
  rw [same]
  clear same perm sub ny
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases hit : y ∈ xs <;> simp [hit,ih,Rat.zero_add]

/-- For any policy that accounts for arrivals and losses, indexed gain equals
the gain computed from every booking's actual duration. -/
theorem Follows.totalGain_eq {I : Type} [DecidableEq I] (bus : I)
    (bookings : List (Booking I T)) {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    (tick : Nat) :
    (indexTrace trace).totalGain fade volume tick =
      GainMix.total (traceDurations bus bookings trace) fade volume tick := by
  classical
  rw [PlaybackIndex.totalGain,indexTrace_snapshot,GainMix.total_trace fade volume bus bookings path]
  obtain ⟨nd,sub⟩ := path.snapshot_valid bus bookings tick
  exact sum_subset _ _ (fun v => (fade v).scaledGain v.slot (volume v) tick)
    nd (requests_nodup bus bookings) sub

theorem playbackIndex_totalGain {I : Type} [DecidableEq I] (pool : VoicePool T)
    (bus : I) (bookings : List (Booking I T)) (fade : Voice T → Fade)
    (volume : Voice T → Rat) (tick : Nat) :
    (pool.playbackIndex bus bookings).totalGain fade volume tick =
      GainMix.total (pool.durations bus bookings) fade volume tick :=
  (pool.follows_frames bus bookings).totalGain_eq fade volume bus bookings tick

end VoicePool
end Gamelib
