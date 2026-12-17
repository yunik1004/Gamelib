import Gamelib.Presentation.Timer
import Gamelib.Time.Spacetime.Delivery
import Gamelib.Time.Spacetime.Order

namespace Gamelib.TimerFormat

/-- A one-shot event when a countdown first reaches or passes a displayed value. -/
structure Cue (E : Type) where
  threshold : Nat
  event : E
  deriving Repr, DecidableEq

variable {E : Type} {plan : PausePlan} (fmt : TimerFormat) (idx : PausePlan.Index plan)
  (start duration : Nat)

/-- Start is a wall timestamp. Duration counts active ticks from that timestamp. -/
def cueTime (threshold : Nat) :=
  max start (idx.due (fmt.atMost (idx.elapsed start + duration) threshold))

theorem cueTime_iff (threshold t : Nat) :
    fmt.cueTime idx start duration threshold ≤ t ↔
      start ≤ t ∧ fmt.countdown idx (idx.elapsed start + duration) t ≤ threshold := by
  rw [cueTime,Nat.max_le,countdown_iff]

def scheduleCue (cue : Cue E) : Timed Nat E :=
  ⟨fmt.cueTime idx start duration cue.threshold,cue.event⟩

variable (cues : List (Cue E))

/-- Schedule once per declaration. Simultaneous events retain declaration order. -/
def scheduleCues : Timeline Nat E :=
  (cues.map (fmt.scheduleCue idx start duration)).mergeSort Timed.noLater

theorem scheduleCues_ordered :
    (fmt.scheduleCues idx start duration cues).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  Timed.sort_ordered _

theorem scheduleCues_at (t : Nat) :
    ((fmt.scheduleCues idx start duration cues).filter (·.atTime == t)).map Timed.event =
      (cues.filter (fun c => fmt.cueTime idx start duration c.threshold == t)).map Cue.event := by
  rw [scheduleCues,Timed.sort_at_tick,List.filter_map,List.map_map]
  rfl

/-- At initialization, emit exactly the cues already due, including ties. -/
theorem scheduleCues_start :
    ((fmt.scheduleCues idx start duration cues).filter (·.atTime == start)).map Timed.event =
      (cues.filter (fun c => fmt.remaining duration 0 ≤ c.threshold)).map Cue.event := by
  rw [scheduleCues_at]
  apply congrArg (List.map Cue.event)
  apply List.filter_congr
  intro c _
  have h := fmt.cueTime_iff idx start duration c.threshold start
  have lower : start ≤ fmt.cueTime idx start duration c.threshold := Nat.le_max_left _ _
  simp [countdown,remaining] at h
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  simp [remaining]
  omega

/-- Between frames, count each crossing once even when the displayed value
skips several thresholds. The output follows wall time, not threshold order. -/
theorem scheduleCues_between (a b : Nat) (started : start ≤ a) :
    let shown := fmt.countdown idx (idx.elapsed start + duration)
    (Timed.between (fmt.scheduleCues idx start duration cues) a b).Perm
      ((cues.filter fun c => shown b ≤ c.threshold && c.threshold < shown a).map
        (fmt.scheduleCue idx start duration)) := by
  unfold scheduleCues Timed.between
  dsimp only
  apply List.Perm.trans ((List.mergeSort_perm _ _).filter _)
  rw [List.filter_map]
  apply List.Perm.of_eq
  apply congrArg (List.map _)
  apply List.filter_congr
  intro c _
  have before := fmt.cueTime_iff idx start duration c.threshold a
  have after := fmt.cueTime_iff idx start duration c.threshold b
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]
  dsimp only [scheduleCue]
  by_cases le : a ≤ b
  · omega
  · have := fmt.countdown_anti idx (idx.elapsed start + duration) (Nat.le_of_not_ge le)
    omega

end Gamelib.TimerFormat
