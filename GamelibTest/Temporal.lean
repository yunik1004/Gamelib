import Gamelib.Verification.Temporal
import Gamelib.Verification.Search

namespace GamelibTest.Temporal
open Gamelib

-- Even values request a response tagged with the next odd number.
private def ack : Response Nat := ⟨(· % 2 == 0),fun a b => b == a+1,⟨0,2,by decide⟩⟩
private def log : Timeline Nat Nat := [⟨3,0⟩,⟨2,1⟩,⟨4,2⟩,⟨5,1⟩,⟨7,3⟩,⟨8,4⟩,⟨8,5⟩]
#guard (ack.obligations 4 log).map Prod.snd == [.pending,.pending]
#guard (ack.obligations 5 log).map Prod.snd == [.met,.pending]
#guard (ack.obligations 8 log).map Prod.snd == [.met,.missed,.met]
#guard ack.status 5 [⟨2,1⟩] ⟨3,0⟩ == .missed

private def timer : Gamelib.System Nat Bool (Timed Nat Nat) :=
  ⟨0,fun tick answer => some ⟨tick+1, [⟨tick,if answer then 1 else 0⟩]⟩⟩
private def timely (t : Trace Nat Bool (Timed Nat Nat)) :=
  !(ack.obligations (t.outcome.state-1) t.outcome.signals).any (·.2 == .missed)
#guard (timer.counterexample [false,true] 2 timely).isNone
#guard (timer.counterexample [false,true] 3 timely).map Trace.actions == some [false,false,false]

private def finish : Progress Nat :=
  ⟨[0,1,2],fun n => [n-1],(· == 0),id⟩
example : finish.Inevitable 2 :=
  finish.inevitable (finish.stalls_iff.mp (by decide)) 2 (by decide)
private def optional := { finish with next := fun n => [n,n-1] }
example : finish.Inevitable 2 := finish.mustFinish 2
example : optional.SoftlockFree 2 := optional.canFinish 2
example : ¬optional.descending := by decide
#guard optional.faults.isEmpty && optional.stalls == [1,2]
#guard ({ finish with next := fun _ => [] } : Progress Nat).stalls == [1,2]
#guard ({ finish with next := fun _ => [3] } : Progress Nat).stalls == [1,2]

end GamelibTest.Temporal
