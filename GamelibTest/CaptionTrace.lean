import Gamelib.Presentation.CaptionTiming
import Gamelib.Time.VoiceStealing.Playback
import Gamelib.Time.Voices.Validation

namespace GamelibTest.CaptionTrace
open Gamelib VoicePool

example {I T : Type} [DecidableEq I] [DecidableEq T] (bus : I)
    (bookings : List (Booking I T)) (pool : VoicePool T) :
    traceIssue bus bookings (pool.frames bus bookings) = none :=
  (traceIssue_eq_none_iff ..).mpr (pool.follows_frames bus bookings)

example {I T : Type} [DecidableEq I] [DecidableEq T] (bus : I)
    (bookings : List (Booking I T)) (rule : Stealing T) :
    traceIssue bus bookings (rule.frames (prepare bus bookings)) = none :=
  (traceIssue_eq_none_iff ..).mpr (rule.follows_frames bus bookings)

-- Matching allocation decisions preserve content, order and display windows.
example {I T C : Type} [DecidableEq I] [DecidableEq T] (bus : I)
    (bookings : List (Booking I T)) (text : Voice T → Option C) (ticks : C → Nat)
    (fade : Voice T → Fade) (level : Voice T → Rat) (lead linger : Nat)
    (reference recorded : List (Frame T)) (ok : allocationIssue reference recorded = none) :
    Caption.timeTrace bus bookings text ticks fade level lead linger reference =
      Caption.timeTrace bus bookings text ticks fade level lead linger recorded := by
  have same := (allocationIssue_eq_none_iff ..).mp ok
  unfold Caption.timeTrace traceGainDurations
  rw [same.traceDurations_eq bus bookings]

private def clips : List (Booking Bool Nat) := [
  ⟨false,1,⟨0,12,by decide⟩⟩, ⟨true,1,⟨1,9,by decide⟩⟩,
  ⟨true,2,⟨6,8,by decide⟩⟩, ⟨true,1,⟨7,9,by decide⟩⟩,
  ⟨true,1,⟨9,12,by decide⟩⟩]

private def policy : Stealing Nat :=
  ⟨1,fun _ old => if old.task == 2 then none else some 0⟩
private def trace := policy.frames (prepare true clips)
private def text (v : Voice Nat) := if v.task == 1 then some v.index else none
private def fade (v : Voice Nat) : Fade := if v.index == 1 then ⟨4,4⟩ else {}
private def level (_ : Voice Nat) : Rat := 1/2
private def rows := Caption.timeTrace true clips text (fun _ => 7) fade level 1 1 trace
private def review (cs : List (Caption Nat)) :=
  Caption.auditGainTrace cs true clips fade level (fun v => (text v).isSome) 1 1 trace

#guard rows.map (fun c => (c.booking,c.content,c.slot.start,c.slot.stop)) ==
  [(1,1,2,7),(4,4,8,13)]
#guard (review rows).ok
#guard (review []).gaps == [(1,3),(4,9)]
#guard (review [⟨1,1,⟨3,5,by decide⟩⟩]).gaps == [(1,5),(4,9)]
#guard (review [⟨3,3,⟨7,8,by decide⟩⟩]).outside.map (·.booking) == [3]

example : (review rows).ok :=
  Caption.timeTrace_audit true clips text (fun _ => 7) fade level 1 1 trace
    ((traceIssue_eq_none_iff true clips trace).mp (by decide))

-- With zero margins, scan every playback tick to recover the exact caption spans.
private def compareTicks (frames : List (Frame Nat)) (rise fall : Nat) (target : Rat) : Bool :=
  let curve := fun (_ : Voice Nat) => Fade.mk rise fall
  let cs := Caption.timeTrace true clips text (fun _ => 9) curve (fun _ => target) 0 0 frames
  let expected := (requests true clips).filterMap fun v => do
    let c ← text v
    let ts := (List.range 12).filter fun t =>
      (snapshot frames t).any fun w => w.index == v.index && target ≤ (curve w).gain w.slot t
    return (v.index,c,← ts.head?,(← ts.getLast?) + 1)
  cs.map (fun c => (c.booking,c.content,c.slot.start,c.slot.stop)) == expected

example : ([trace,(VoicePool.mk 0 id).frames true clips,(VoicePool.mk 2 id).frames true clips].all
    fun frames => [0,1,4,10].all fun rise => [0,1,4,10].all fun fall =>
      ([-1,0,1/3,1/2,1,2] : List Rat).all (compareTicks frames rise fall)) = true := by
  native_decide

end GamelibTest.CaptionTrace
