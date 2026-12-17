import Gamelib.Presentation.Feedback.LagCount

namespace GamelibTest.CueLagReport
open Gamelib

private abbrev Row := Timed Nat (Cue Nat Bool Nat)
private def rule (channel : Bool) : CueRule Nat Bool Nat :=
  ⟨⟨0,7⟩,channel,[1],⟨0,10,by decide⟩,⟨1,1,by decide⟩⟩
private def flash := rule false
private def sound := rule true
private def row (t : Nat) (channel : Bool) : Row := ⟨t,7,channel,1⟩
private def lag : Interval Int := ⟨-1,2,by decide⟩
private def report (trace : List Row) := flash.lagIssues sound trace lag

#guard report [row 4 false,row 3 true,row 6 true] == []
#guard report [row 4 false] == []
#guard report [row 3 true] == []
#guard report [row 4 false,row 11 true,⟨0,8,true,1⟩,⟨0,7,true,2⟩] == []
#guard report [row 8 true,row 4 false,row 1 true,row 4 false] ==
  [⟨1,0,4⟩,⟨1,2,-3⟩,⟨3,0,4⟩,⟨3,2,-3⟩]
#guard flash.lagIssues flash [row 4 false] ⟨1,1,by decide⟩ == [⟨0,0,0⟩]

private def traces : Nat → List (List Row)
  | 0 => [[]]
  | n+1 =>
    let tails := traces n
    [row 0 false,row 4 false,row 0 true,row 3 true,row 11 true].flatMap fun a =>
      tails.map (a :: ·)

private def reference (trace : List Row) : List CueRule.LagIssue :=
  (List.range trace.length).flatMap fun i =>
    (List.range trace.length).filterMap fun j => do
      let a ← trace[i]?
      let b ← trace[j]?
      guard (flash.accepts a && sound.accepts b)
      let delta := (b.atTime : Int) - a.atTime
      guard (delta < -1 ∨ 2 < delta)
      return ⟨i,j,delta⟩

#guard ((List.range 5).flatMap traces).all fun xs =>
  let expected := reference xs
  report xs == expected && flash.lagIssueCount sound xs lag == expected.length

-- Extremes are inclusive. Two outlier sources each miss just one target.
#guard report [row 6 true,row 4 false,row 3 true,row 5 false,row 3 false] ==
  [⟨3,2,-2⟩,⟨4,0,3⟩]

-- Each recording has 50,000 sources and 50,000 targets. A direct scan
-- would visit 2,500,000,000 pairs even for the empty report.
private def recording (a b : Nat) :=
  row 6 true :: (List.replicate 49998 [row 4 false,row 5 true]).flatten ++
    [row 3 true,row a false,row b false]

#guard report (recording 4 4) == []
#guard report (recording 5 3) == [⟨99998,99997,-2⟩,⟨99999,0,3⟩]

-- Every source misses the first target and passes the remaining 49,999.
private def isolated :=
  row 6 true :: (List.replicate 49999 [row 3 false,row 5 true]).flatten ++ [row 3 false]

#guard report isolated == (List.range 50000).map fun i => ⟨2*i+1,0,3⟩

-- All three sources miss the final target. Vary the earlier six targets
-- across four ticks, including duplicates and descending timestamps.
private def indexedCase (n : Nat) :=
  let targets := (List.range 6).map fun i => row (2 * (n / 4^i % 4)) true
  let xs := [row 3 false,row 4 false,row 5 false] ++ targets ++ [row 10 true]
  let expected := reference xs
  report xs == expected && flash.lagIssueCount sound xs lag == expected.length

#guard (List.range 4096).all indexedCase
#guard flash.lagIssues flash (List.replicate 8 (row 4 false)) ⟨1,1,by decide⟩ ==
  (List.range 8).flatMap fun i => (List.range 8).map fun j => ⟨i,j,0⟩

-- Include negative cuts and all ties at either closed endpoint.
private def ties := [row 1 false,row 3 true,row 0 true,row 3 true,row 0 true]
#guard flash.lagIssueCount sound ties lag == 0
#guard flash.lagIssueCount sound ties ⟨-1,-1,by decide⟩ == 2
#guard flash.lagIssueCount sound ties ⟨-4,-2,by decide⟩ == 4
#guard flash.lagIssueCount sound ties ⟨2,2,by decide⟩ == 2
#guard flash.lagIssueCount sound isolated lag == 50000
#guard flash.lagIssueCount flash (List.replicate 100000 (row 4 false)) ⟨1,1,by decide⟩ ==
  10000000000

-- Each source tick (4 or 2) accepts exactly one quarter of the targets.
-- Count the other three quarters without materializing the pairs.
private def dense := (List.replicate 12500 [
  row 0 true,row 4 false,row 5 true,row 2 false,
  row 9 true,row 4 false,row 2 true,row 2 false]).flatten
#guard flash.lagIssueCount sound dense lag == 1875000000

end GamelibTest.CueLagReport
