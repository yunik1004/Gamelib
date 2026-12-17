import Gamelib.Presentation.CaptionGain.Playback
import Gamelib.Time.Voices.Planning

/-! Find the smallest priority pool that meets playback minimums and caption timing. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type} [DecidableEq I] (rows : List (Caption C))
  (bus : I) (bookings : List (Booking I T))
  (fade : Voice T → Fade) (level : Voice T → Rat)
  (required : Voice T → Bool) (lead linger : Nat) (need : Voice T → Nat)

/-- Find the least voice limit passing both checks, or none if every limit fails. -/
def minimumVoices (priority : T → Nat) :=
  leastForDurations bus bookings priority fun ds =>
    (auditPlaybackDurations rows fade level required lead linger need ds).ok

theorem minimumVoices_spec (priority : T → Nat) :
    let passes := fun n => (auditPlayback rows ⟨n,priority⟩ bus bookings fade level
      required lead linger need).ok
    match minimumVoices rows bus bookings fade level required lead linger need priority with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k :=
  leastForDurations_spec bus bookings priority (fun ds =>
    (auditPlaybackDurations rows fade level required lead linger need ds).ok)

end Gamelib.Caption
