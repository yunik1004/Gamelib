import Gamelib.Presentation.CaptionLocale
import Gamelib.Presentation.Captions.Intervals

namespace GamelibTest.CaptionComparison
open Gamelib

private def source : List (Caption Nat) :=
  [⟨1,10,Window.mk 2 4⟩,⟨1,20,Window.mk 5 8⟩,⟨1,20,Window.mk 5 8⟩]
private def target : List (Caption String) :=
  [⟨1,"A",Window.mk 2 4⟩,⟨1,"B",Window.mk 5 8⟩,⟨1,"C",Window.mk 5 8⟩]

#guard Caption.firstTimingDifference? source target == none
#guard Caption.firstTimingDifference? source target.reverse == some 0
#guard Caption.firstTimingDifference? source (target.take 2) == some 2
#guard Caption.firstTimingDifference? source (target.set 1 ⟨1,"B",Window.mk 5 9⟩) == some 1
#guard Caption.firstTimingDifference? source (target.set 2 ⟨2,"C",Window.mk 5 8⟩) == some 2

private def ds : List (VoicePool.Voice Unit × Nat) := [(⟨1,(),Window.mk 1 9⟩,5)]
private def audit {C} (xs : List (Caption C)) :=
  Caption.auditDurations xs ds (·.slot.start) (fun _ => true) 0 0
#guard (audit target).gaps == [(1,1)]
#guard (audit target).outside.map Caption.content == ["B","C"]
#guard (audit source).outside.map Caption.timing == (audit target).outside.map Caption.timing

example (review : Window) :
    Caption.timingByBooking source ds (·.slot.start) (fun _ => true) 0 0 review =
      Caption.timingByBooking target ds (·.slot.start) (fun _ => true) 0 0 review :=
  Caption.timingByBooking_eq_of_timing_eq source ds _ _ _ _ (other := target) rfl review

example {L K V T : Type} (text : Localizer L K V) (values : L → Caption K → V → Option String)
    (locale : L) (rows : List (Caption K)) (out : List (Caption String))
    (ok : Caption.translate text values locale rows = .ok out)
    (playback : List (VoicePool.Voice T × Nat)) (review : Window) :
    Caption.timingByBooking out playback (·.slot.start) (fun _ => true) 0 0 review =
      Caption.timingByBooking rows playback (·.slot.start) (fun _ => true) 0 0 review :=
  Caption.timingByBooking_eq_of_timing_eq _ _ _ _ _ _
    (Caption.translate_timing text values locale ok) review

end GamelibTest.CaptionComparison
