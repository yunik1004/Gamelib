import Gamelib.Interaction.ChartIndex
import Gamelib.Interaction.TimingAudit
import Gamelib.Interaction.InputIndex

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

private def raw : Timeline Nat (KeyChange Nat) :=
  [⟨9,3,true⟩,⟨1,0,true⟩,⟨2,0,false⟩,⟨12,3,true⟩,⟨4,0,true⟩]
private def prepared := KeyChange.prepare raw

#guard prepared.keys == [3,0]
#guard prepared.audit rules == [(3,.missingRelease 9 11),(0,.earlyRelease 1 2 3)]
#guard (rules 0).firstIssue? (prepared.lookup 0) == some (.earlyRelease 1 2 3)
#guard (rules 7).firstIssue? (prepared.lookup 7) == none
#guard prepared.quiet 7 ⟨0,10,by decide⟩
#guard !prepared.quiet 7 ⟨0,10,by decide⟩ true
#guard prepared.quiet 0 ⟨3,3,by decide⟩
#guard !prepared.quiet 0 ⟨3,4,by decide⟩
#guard (KeyChange.prepare ([] : Timeline Nat (KeyChange Nat))).keys == []

private def chart : List (InputCue Nat) := [
  .press {key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 2},
  .rest 0 ⟨1,2,by decide⟩,
  .press {key := 1, start := 0, target := ⟨0,1,by decide⟩, stop := 1},
  .rest 2 ⟨0,3,by decide⟩]

#guard prepared.lastTick == 12
#guard prepared.presses == [⟨1,0,1⟩,⟨4,0,4⟩,⟨0,3,9⟩]
#guard (prepared.judge chart 0).unused == []
#guard (prepared.judge chart 1).results ==
  [(.hit,some 1),(.missed,none),(.missed,none),(.pending,none)]
#guard (prepared.judge chart 4).unused == [⟨4,0,4⟩]
#guard (prepared.review rules chart).judgments.unused == [⟨4,0,4⟩,⟨0,3,9⟩]
#guard !(prepared.review rules chart).passed
#guard ((KeyChange.prepare []).review rules [.rest 0 ⟨1,10^40,by decide⟩]).passed

private def same (a b : Judgments Nat) : Bool :=
  a.results == b.results && a.unused == b.unused

-- Repeated down reports cannot claim a prompt until the key comes up.
private def carried := KeyChange.prepareChart
  [⟨1,0,true⟩,⟨1,0,false⟩,⟨1,0,true⟩] [0,0,2]

#guard carried.presses == [⟨2,0,1⟩]
#guard (carried.judge chart 1).results ==
  [(.hit,some 2),(.missed,none),(.missed,none),(.missed,none)]
#guard (KeyChange.prepareChart [⟨1,0,true⟩,⟨1,0,false⟩] [0]).presses == []
#guard ((KeyChange.prepareChart [] [2]).judge [.rest 2 ⟨0,0,by decide⟩] 0).results ==
  [(.missed,none)]
#guard ((KeyChange.prepareChart []).judge [.rest 2 ⟨0,0,by decide⟩] 0).results ==
  [(.hit,none)]

private def compareIndex (n : Nat) : Bool :=
  let events : Timeline Nat (KeyChange Nat) := (List.range 4).map fun i =>
    let code := n / (8^i)
    ⟨code%2,code/2%2,code/4%2 == 1⟩
  let idx := KeyChange.prepare events
  let relaxed := fun _ : Nat => Timing.mk 0 0 0
  let full := idx.review rules chart
  let reference := review rules chart events
  same full.judgments reference.judgments && full.issues == reference.issues &&
    full.passed == reference.passed &&
    ([0,1,2,3].all fun now => same (idx.judge chart now) (judge chart events now)) &&
    ([[0],[1,1,2],[0,1,2]].all fun held =>
      let partialChart := KeyChange.prepareChart events held
      partialChart.presses == Press.edges events held &&
        [0,1,2,3].all fun now =>
          same (partialChart.judge chart now) (judge chart events now held)) &&
    idx.keys == (events.map (·.event.key)).eraseDups &&
    idx.audit rules == Timing.audit rules events &&
    idx.audit relaxed == Timing.audit relaxed events &&
    [0,1,2].all fun key =>
      let lane := (events.mergeSort Timed.noLater).filter (·.event.key == key)
      (idx.lookup key).events == lane &&
        [false,true].all fun held =>
          [0,1,2].all fun t =>
            let span : Interval Nat := ⟨t,t+1,by omega⟩
            idx.quiet key span held == KeyChange.quiet key span events held

example : ((List.range (8^4)).all compareIndex) = true := by native_decide

end GamelibTest.TimingAudit
