import Gamelib.Time.Voices.Accounting
import Gamelib.Core.Grouping.Ordered

/-! Validate recorded voice allocation against the original booking schedule. -/

namespace Gamelib.VoicePool

variable {I T : Type}

/-- The first mismatch in frame order. Check ticks before voice membership. -/
inductive TraceIssue where
  | missingFrame (expected : Nat)
  | extraFrame (actual : Nat)
  | wrongTick (expected actual : Nat)
  | accounting (tick : Nat)
  deriving Repr, DecidableEq

variable [DecidableEq T]

private def inspectFrames (starts : Nat → List (Voice T)) (active : List (Voice T)) :
    List Nat → List (Frame T) → Option TraceIssue
  | [], [] => none
  | t :: _, [] => some (.missingFrame t)
  | [], f :: _ => some (.extraFrame f.tick)
  | t :: ts, f :: fs =>
    if f.tick ≠ t then some (.wrongTick t f.tick)
    else if (f.playing ++ f.lost).Perm ((active.filter fun v => v.slot.active t) ++ starts t)
      then inspectFrames starts f.playing ts fs
      else some (.accounting t)

private theorem inspectFrames_iff (vs active : List (Voice T)) (ts : List Nat) (fs : List (Frame T)) :
    inspectFrames (fun t => (startBatches vs).getD t []) active ts fs = none ↔
      Follows vs active ts fs := by
  induction ts generalizing active fs with
  | nil =>
    cases fs with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => exact ⟨by simp [inspectFrames], fun h => by cases h⟩
  | cons t ts ih =>
    cases fs with
    | nil => exact ⟨by simp [inspectFrames], fun h => by cases h⟩
    | cons f fs =>
      have lookup := groupByKey_lookup (fun v : Voice T => v.slot.start) vs t
      change (startBatches vs).getD t [] = _ at lookup
      rw [inspectFrames,lookup]
      constructor
      · split
        · simp
        · rename_i same
          obtain ⟨tick,playing,lost⟩ := f
          have eq : tick = t := by simpa using same
          subst tick
          split
          · rename_i account
            exact fun h => .cons account ((ih playing fs).mp h)
          · simp
      · intro h
        cases h with
        | cons account tail =>
          simp only [ne_eq,not_true_eq_false,ite_false,account,ite_true]
          exact (ih _ _).mpr tail

/-- Decide voice accounting for a given starting state and sequence of ticks. -/
instance (vs active : List (Voice T)) (ts : List Nat) (fs : List (Frame T)) :
    Decidable (Follows vs active ts fs) :=
  decidable_of_iff _ (inspectFrames_iff vs active ts fs)

variable [DecidableEq I] (bus : I) (bookings : List (Booking I T)) (trace : List (Frame T))

/-- Require one frame per distinct start tick on the selected bus. The playing
and lost lists together must account for all survivors and arrivals, in any
order. Compare the complete voice, including its original booking index.
This check imposes no channel limit or priority policy. -/
def traceIssue : Option TraceIssue :=
  let batches := startBatches (requests bus bookings)
  inspectFrames (fun t => batches.getD t []) [] batches.keys trace

theorem traceIssue_eq_none_iff :
    traceIssue bus bookings trace = none ↔
      Follows (requests bus bookings) [] (times (requests bus bookings)) trace :=
  inspectFrames_iff _ _ _ _

/-- The first mismatch against a reference policy. Counts and survivor indices
are reported only when both frames account for the same voices. -/
inductive AllocationIssue where
  | trace (issue : TraceIssue)
  | playingCount (tick expected actual : Nat)
  | selection (tick : Nat) (expected actual : List Nat)
  deriving Repr, DecidableEq

/-- Compare a recorded trace with reference frames from a chosen policy.
The reference determines the channel limit, priority and tie decisions.
Use traceIssue to check an untrusted reference before comparing decisions. -/
def allocationIssue : List (Frame T) → List (Frame T) → Option AllocationIssue
  | [], [] => none
  | e :: _, [] => some (.trace (.missingFrame e.tick))
  | [], f :: _ => some (.trace (.extraFrame f.tick))
  | e :: es, f :: fs =>
    if e.tick ≠ f.tick then some (.trace (.wrongTick e.tick f.tick))
    else if e.playing.Perm f.playing ∧ e.lost.Perm f.lost then allocationIssue es fs
    else if ¬ (e.playing ++ e.lost).Perm (f.playing ++ f.lost) then
      some (.trace (.accounting e.tick))
    else if e.playing.length ≠ f.playing.length then
      some (.playingCount e.tick e.playing.length f.playing.length)
    else some (.selection e.tick (e.playing.map Voice.index) (f.playing.map Voice.index))

theorem allocationIssue_eq_none_iff (reference trace : List (Frame T)) :
    allocationIssue reference trace = none ↔ SameAllocation reference trace := by
  induction reference generalizing trace with
  | nil => cases trace <;> simp [allocationIssue,SameAllocation]
  | cons e es ih =>
    cases trace with
    | nil => simp [allocationIssue,SameAllocation]
    | cons f fs =>
      rw [allocationIssue,SameAllocation]
      split
      · simp_all
      · split
        · simp_all
        · split <;> try split
          all_goals simp_all <;> grind

end Gamelib.VoicePool
