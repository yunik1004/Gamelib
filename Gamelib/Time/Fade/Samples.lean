import Gamelib.Time.Fade.Basic
import Gamelib.Time.Voices.Trace

/-! Sample surviving voices from a recorded trace or its playback index. -/

namespace Gamelib

/-- Sample only surviving voices. A silent tick still occupies the voice. -/
def VoicePool.gains {T : Type} (trace : List (VoicePool.Frame T))
    (fade : VoicePool.Voice T → Fade) (tick : Nat) :=
  (VoicePool.snapshot trace tick).map fun v => (v,(fade v).gain v.slot tick)

theorem VoicePool.gains_voices {T : Type} (trace : List (VoicePool.Frame T))
    (fade : VoicePool.Voice T → Fade) (tick : Nat) :
    (VoicePool.gains trace fade tick).map Prod.fst = VoicePool.snapshot trace tick := by
  simp [VoicePool.gains,Function.comp_def]

namespace VoicePool
variable {T : Type}

/-- Sample the current voices in playback order, including those at zero gain. -/
def PlaybackIndex.gains (idx : PlaybackIndex T) (fade : Voice T → Fade) (tick : Nat) :=
  (idx.snapshot tick).map fun v => (v,(fade v).gain v.slot tick)

@[simp] theorem indexTrace_gains (trace : List (Frame T)) (fade : Voice T → Fade) (tick : Nat) :
    (indexTrace trace).gains fade tick = gains trace fade tick := by
  simp [PlaybackIndex.gains,gains]

end VoicePool
end Gamelib
