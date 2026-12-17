import Gamelib.Time.TimeTrial

open Gamelib TimeTrial
namespace TimeTrialTest

def track : TimeTrial Bool := { gates := [false,true], laps := 2 }
def first : List (Crossing Bool) :=
  [⟨2,.gate true⟩,⟨1,.gate false⟩,⟨1,.finish⟩,⟨1,.gate true⟩,⟨2,.finish⟩]
def second : List (Crossing Bool) :=
  [⟨1,.gate false⟩,⟨2,.gate true⟩,⟨1,.finish⟩]
def best : Records := ⟨some 5,some 10⟩

#guard (track.run (first.take 3)).next == some (.gate true)
#guard (track.run (first.take 3)).elapsed == 4
#guard (track.run first).lapTimes == [7]
#guard (track.finish best first).isNone
#guard (track.run first).resume second == track.run (first ++ second)
#guard track.run (first ++ second ++ first) == track.run (first ++ second)
#guard (track.finish best (first ++ second)).any fun r =>
  r.laps == [7,4] && r.delta == some 1 && r.updated == ⟨some 4,some 10⟩
#guard (track.finish {} (first ++ second)).any fun r =>
  r.delta == none && r.updated == ⟨some 4,some 11⟩
#guard (track.finish ⟨some 3,some 15⟩ (first ++ second)).any fun r =>
  r.delta == some (-4) && r.updated == ⟨some 3,some 11⟩
#guard (track.finish ⟨some 4,some 11⟩ (first ++ second)).any fun r =>
  r.delta == some 0 && r.updated == r.previous

def repeated : TimeTrial Bool := { gates := [true,true] }
#guard (repeated.run [⟨0,.gate true⟩,⟨1,.finish⟩]).next == some (.gate true)
def sprint : TimeTrial Unit := { gates := [] }
#guard (sprint.finish {} [⟨0,.finish⟩,⟨5,.finish⟩]).any fun r => r.laps == [0]

def traces : Nat → List (List (Mark Bool))
  | 0 => [[]]
  | n+1 => (traces n).flatMap fun xs =>
    [Mark.gate false,.gate true,.finish].map (· :: xs)

-- Find the earliest prefix containing each full lap, independent of the state machine.
def agrees (xs : List (Mark Bool)) : Bool :=
  let lap := [Mark.gate false,.gate true,.finish]
  let firstEnd := fun target : List (Mark Bool) =>
    (List.range (xs.length+1)).find? fun n => target.isSublist (xs.take n)
  let log := xs.map fun m => Crossing.mk 1 m
  let state := track.run log
  let a := firstEnd lap
  let b := firstEnd (lap ++ lap)
  let times := a.toList ++ (b.map fun t => t - a.getD 0).toList
  state.lapTimes == times && state.elapsed == b.getD xs.length &&
    (track.finish best log).map Result.total == b &&
    (List.range (xs.length+1)).all fun n =>
      (track.run (log.take n)).resume (log.drop n) == state

#guard (traces 8).all agrees

#guard TimeTrial.Result.total ⟨{},List.replicate 100000 2⟩ == 200000
#guard TimeTrial.State.elapsed (G := Nat) ⟨[],3,List.replicate 100000 2⟩ == 200003

end TimeTrialTest
