import Gamelib.Presentation.CaptionGain.Planning
import Gamelib.Time.VoiceLimits

/-! Compare caption timing and playback minimums across voice limits and allocation policies. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type} [DecidableEq I] (rows : List (Caption C))
  (bus : I) (bookings : List (Booking I T)) (fade : Voice T → Fade)
  (required : Voice T → Bool) (lead linger : Nat) (need : Voice T → Nat)
  (volume threshold : Voice T → Rat)

/-- Check all pool sizes for the same volume, fade and caption requirements.
The admission policy and the per-booking inputs stay fixed across sizes. -/
def mixLimits (rule : Allocation T) : Limits :=
  rule.limits bus bookings fun ds =>
    (auditPlaybackDurations rows fade (fun v => Fade.levelFor (volume v) (threshold v))
      required lead linger need ds).ok

theorem mixLimits_passes (rule : Allocation T) (k : Nat) :
    (mixLimits rows bus bookings fade required lead linger need volume threshold rule).passes k =
      (auditMix rows bus bookings fade required lead linger need volume threshold
        (rule.frames (prepare bus bookings) k)).ok :=
  rule.limits_passes bus bookings
    (fun ds => (auditPlaybackDurations rows fade (fun v => Fade.levelFor (volume v) (threshold v))
      required lead linger need ds).ok) k

end Gamelib.Caption
