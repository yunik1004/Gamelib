import Gamelib.Presentation.CaptionLocale.Translation
import Gamelib.Presentation.Captions.Playback

/-! Check playback coverage once for all successful translations. -/

namespace Gamelib.Caption

section Translation
variable {L K V : Type} (text : Localizer L K V) (values : L → Caption K → V → Option String)
    (locale : L)

/-- Successful translations keep gap positions and the timing of each
out-of-bounds row, including duplicate occurrences. -/
theorem translate_audit_timing {I T : Type} [DecidableEq I] {rows : List (Caption K)}
    {out : List (Caption String)} (hit : translate text values locale rows = .ok out)
    (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
    (required : VoicePool.Voice T → Bool) (lead linger : Nat) :
    let original := audit rows pool bus bookings required lead linger
    let result := audit out pool bus bookings required lead linger
    result.gaps = original.gaps ∧ result.outside.map timing = original.outside.map timing :=
  auditDurations_eq_of_timing_eq out (pool.durations bus bookings) (·.slot.start)
    required lead linger (translate_timing text values locale hit)

/-- One timing check suffices for every successful translation of the same schedule. -/
theorem translate_audit_ok {I T : Type} [DecidableEq I] {rows : List (Caption K)}
    {out : List (Caption String)} (hit : translate text values locale rows = .ok out)
    (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
    (required : VoicePool.Voice T → Bool) (lead linger : Nat) :
    (audit out pool bus bookings required lead linger).ok =
      (audit rows pool bus bookings required lead linger).ok := by
  obtain ⟨gaps,extra⟩ := translate_audit_timing text values locale hit pool bus bookings
    required lead linger
  have empty := congrArg List.isEmpty extra
  simp only [List.isEmpty_map] at empty
  simp only [Report.ok,gaps,empty]

end Translation
end Gamelib.Caption
