import Gamelib.Interaction.TimingAudit

namespace GamelibTest.TimingAudit
open Gamelib Gamelib.InputCue

private def rules (_ : Nat) : Timing := {hold := 2, gap := 5, recovery := 1}
private def check := Timing.audit rules

#guard check [] == []
#guard check [⟨4,0,false⟩,⟨2,0,true⟩] == []
#guard check [⟨2,0,true⟩,⟨3,0,true⟩,⟨4,0,false⟩,⟨6,0,false⟩,⟨7,0,true⟩,⟨9,0,false⟩] == []
#guard check [⟨2,0,true⟩,⟨3,0,false⟩] == [(0,.earlyRelease 2 3 4)]
#guard check [⟨2,0,true⟩,⟨4,0,false⟩,⟨6,0,true⟩] == [(0,.earlyPress 6 7 5)]
#guard check [⟨2,0,true⟩,⟨7,0,false⟩,⟨7,0,true⟩] == [(0,.earlyPress 7 7 8)]
#guard check [⟨2,0,true⟩,⟨7,0,true⟩,⟨7,0,false⟩] == []
#guard check [⟨9,3,true⟩,⟨1,0,true⟩,⟨2,0,false⟩,⟨12,3,true⟩,⟨4,0,true⟩] ==
  [(3,.missingRelease 9 11),(0,.earlyRelease 1 2 3)]

-- Compare two completed presses with the three independent duration inequalities.
private def durations (i : Nat) : Bool :=
  let first := i%4
  let pause := i/4%4
  let second := i/16%4
  let hold := i/64%4
  let gap := i/256%4
  let recovery := i/1024%4
  let timing := fun _ : Nat => Timing.mk hold recovery gap
  let b := first+pause
  let events := [Timed.mk 0 (KeyChange.mk 0 true),⟨first,0,false⟩,
    ⟨b,0,true⟩,⟨b+second,0,false⟩]
  (Timing.audit timing events).isEmpty ==
    (hold ≤ first && hold ≤ second && recovery ≤ pause && gap ≤ b)

#guard (List.range 4096).all durations

end GamelibTest.TimingAudit
