import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Feedback.Rules
import Gamelib.Time.Voices.Measurement
import Gamelib.Time.Voices.Validation

/-! Relate recorded voice playback to the original cue requests on one channel. -/

namespace Gamelib.CuePlayback
open VoicePool

/-- The row refers to the full recording, including cues on other channels. -/
structure Request (E C I : Type) where
  row : Nat
  cue : Cue E C I
  deriving Repr, DecidableEq

variable {E C I : Type} [DecidableEq C]

/-- Book each matching cue in input order. The clip length counts ticks from
the request, including its start and excluding the stop. -/
def bookings (channel : C) (length : I → {n : Nat // 0 < n})
    (trace : Timeline Nat (Cue E C I)) : List (Booking Unit (Request E C I)) :=
  filterMapIndexed (fun e i =>
    if e.event.channel = channel then
      let n := length e.event.asset
      some ⟨(),⟨i,e.event⟩,⟨e.atTime,e.atTime+n.val,Nat.lt_add_of_pos_right n.property⟩⟩
    else none) 0 trace

theorem booking_source (channel : C) (length : I → {n : Nat // 0 < n})
    (trace : Timeline Nat (Cue E C I)) {b : Booking Unit (Request E C I)}
    (h : b ∈ bookings channel length trace) :
    trace[b.task.row]? = some ⟨b.slot.start,b.task.cue⟩ ∧ b.task.cue.channel = channel ∧
      b.slot.stop = b.slot.start + (length b.task.cue.asset).val := by
  obtain ⟨i,⟨t,c⟩,atRow,eq⟩ := (mem_filterMapIndexed ..).mp h
  simp only [Nat.zero_add] at eq
  split at eq
  · cases eq
    exact ⟨atRow,by assumption,rfl⟩
  · contradiction

variable [DecidableEq E] [DecidableEq I]
  (clips : List (Booking Unit (Request E C I))) (frames : List (Frame (Request E C I)))
  (need : Request E C I → Nat)

/-- Reject incomplete or inconsistent playback evidence first. Otherwise
return each short voice and its played ticks in booking order. This checks
frame accounting, independent of the mixer's priority policy or output gain. -/
def shortfalls : Except TraceIssue (List (Voice (Request E C I) × Nat)) :=
  match traceIssue () clips frames with
  | some issue => .error issue
  | none => .ok ((traceDurations () clips frames).filter fun (v,n) => n < need v.task)

/-- A clean report requires every requested initial tick in the recorded snapshots. -/
theorem shortfalls_ok_iff :
    shortfalls clips frames need = .ok [] ↔
      Follows (requests () clips) [] (times (requests () clips)) frames ∧
      ∀ v ∈ requests () clips, ∀ t, v.slot.start ≤ t → t < v.slot.start + need v.task →
        v ∈ snapshot frames t := by
  unfold shortfalls
  rw [← traceIssue_eq_none_iff]
  cases h : traceIssue () clips frames with
  | some => simp
  | none =>
    simp only [Except.ok.injEq,true_and]
    exact ((traceIssue_eq_none_iff _ _ _).mp h).shortfalls_empty_iff () clips
      (fun v => need v.task)

end Gamelib.CuePlayback
