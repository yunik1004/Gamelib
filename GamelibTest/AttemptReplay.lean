import Gamelib.Core.Probability.Rates
import Gamelib.Simulation.AttemptReplay

namespace GamelibTest.AttemptReplay
open Gamelib

private def pity : AttemptPlan Nat where
  goal := (· == 2)
  next
    | 0 => some ⟨2,⟨[(2,1),(1,3)],by decide⟩⟩
    | 1 => some ⟨3,⟨[(2,4),(3,2)],by decide⟩⟩
    | _ => none

private def stream : TicketSource Nat 4 where
  next i := (([3,3,3,1,2] : List (Fin 4))[i]?.getD 0,i+1)

private def win := pity.toPolicy.replay stream 2 5 3 0 0

#guard win.last == ⟨2,5,2⟩
#guard win.trace.rows == [⟨⟨1,2,1⟩,3,1⟩,⟨⟨2,5,2⟩,0,4⟩]
#guard win.trace.state == 5
#guard win.trace.status == .complete
#guard pity.stopReason 5 3 win.last == some .success
#guard (pity.outcomes 0 5 3).probability (· == win.last) == 1/2

private def retry := pity.toPolicy.replay stream 1 5 3 0 0
#guard retry.last == ⟨1,2,1⟩
#guard retry.trace == ⟨[⟨⟨1,2,1⟩,3,1⟩],3,.exhausted 2⟩
#guard pity.stopReason 5 3 retry.last == none
#guard retry.trace.firstDifference win.trace == some 1

private def poor := pity.toPolicy.replay stream 2 4 3 0 0
#guard poor.last == retry.last
#guard poor.reason == some (.insufficient 3)
#guard retry.reason == none
#guard win.reason == some .success
#guard (pity.toPolicy.replay stream 2 5 1 0 0).reason == some .limit
#guard poor.trace.state == 1
#guard poor.trace.status == .complete
#guard pity.stopReason 4 3 poor.last == some (.insufficient 3)
#guard (pity.toPolicy.replay stream 2 5 1 0 0).trace == poor.trace
#guard pity.stopReason 5 1 poor.last == some .limit
#guard (pity.toPolicy.replay stream 0 0 0 7 2).trace == ⟨[],7,.complete⟩
#guard pity.stopReason 0 0 ⟨2,0,0⟩ == some .success
#guard (pity.toPolicy.replay stream 0 0 3 7 3).trace == ⟨[],7,.complete⟩
#guard pity.stopReason 0 3 ⟨3,0,0⟩ == some .exhausted

private def tiny : TicketSource Nat 1 := ⟨fun i => (0,i+1)⟩
#guard pity.toPolicy.replay tiny 5 10 3 0 0 == ⟨⟨0,0,0⟩,none,[],0,.tooLarge 4⟩

-- The price depends on the remaining draw count. A low balance disables
-- the expensive option and a free final draw still consumes one bit.
private def policy : AttemptPolicy Nat where
  goal := (· == 3)
  choose s funds left :=
    let price := if left == 1 then 0 else if funds ≥ 2 then 2 else 1
    some ⟨price,⟨[(s+1,1),(s,1)],by simp⟩⟩

private def bits : TicketSource Nat 2 where
  next seed := (⟨seed%2,by omega⟩,seed/2)

private def check (budget limit : Nat) :=
  let expected := policy.outcomes 0 budget limit
  let runs := (List.range (2^limit)).map fun seed =>
    policy.replay bits 1 budget limit seed 0
  runs.all (fun r => r.trace.status == .complete &&
    r.trace.consumed == r.last.attempts && r.trace.rows.length == r.last.attempts) &&
    expected.rates.all fun (r,p) =>
      let count := runs.countP (fun out => out.last == r)
      (count : Rat) / runs.length == p

#guard (List.range 7).all fun b => (List.range 6).all (check b)

#guard pity.toPolicy.resume stream 1 5 3 retry == win
#guard pity.toPolicy.resume stream 0 5 3 retry == retry
#guard pity.toPolicy.resume stream 2 4 3 poor == poor
#guard pity.toPolicy.resume stream 1 5 3 win == win

private def slow : TicketSource Nat 4 where
  next n := (([3,3,3,3,3,1,2] : List (Fin 4))[n]?.getD 0,n+1)

private def stopped := pity.toPolicy.replay slow 1 5 3 0 0
private def interrupted := pity.toPolicy.resume slow 1 5 3 stopped
private def paid := pity.toPolicy.resume slow 1 5 3 interrupted

#guard interrupted.last == ⟨1,2,1⟩
#guard interrupted.trace == ⟨[⟨⟨1,2,1⟩,3,1⟩],5,.exhausted 4⟩
#guard paid.trace == ⟨[⟨⟨1,2,1⟩,3,1⟩,⟨⟨2,5,2⟩,0,6⟩],7,.complete⟩
#guard paid == pity.toPolicy.replay slow 3 5 3 0 0

private def words : TicketSource Nat 4 where
  next n := (⟨n%4,by omega⟩,n/4)

#guard (List.range 256).all fun seed => (List.range 3).all fun fuel =>
  let saved := pity.toPolicy.replay words fuel 5 3 seed 0
  (List.range 3).all fun extra =>
    pity.toPolicy.resume words extra 5 3 saved == pity.toPolicy.replay words (fuel+extra) 5 3 seed 0

#guard (pity.toPolicy.checkedResume stream 1 1 5 3 0 0 retry).toOption == some win

-- Padding the second table must preserve both the failed two-word attempt
-- and the successful retry, including the original ticket and cost.
private def sparse (n : Nat) : AttemptPlan Nat where
  goal := pity.goal
  next
    | 1 => some ⟨3,⟨List.replicate n (0,0) ++ [(2,4),(3,2)],by simp⟩⟩
    | s => pity.next s

#guard
  let p := (sparse 99998).toPolicy
  let saved := p.replay stream 1 5 3 0 0
  saved == retry && p.resume stream 0 5 3 saved == retry &&
    p.resume stream 1 5 3 saved == win &&
    (p.checkedResume stream 1 1 5 3 0 0 saved).toOption == some win
#guard (pity.toPolicy.checkedResume stream 1 1 5 3 0 0 poor).toOption == none
#guard retry.issue poor == some (.trace (.status (.exhausted 2) .complete))
#guard retry.issue {retry with last := ⟨1,5,1⟩} == some (.last ⟨1,2,1⟩ ⟨1,5,1⟩)
#guard win.issue {win with trace := {win.trace with state := 8}} == some (.trace (.state 5 8))
#guard win.issue {win with trace := {win.trace with rows :=
    [⟨⟨1,2,1⟩,3,1⟩,⟨⟨2,5,2⟩,0,2⟩]}} ==
  some (.trace (.row 1 (some ⟨⟨2,5,2⟩,0,4⟩) (some ⟨⟨2,5,2⟩,0,2⟩)))

-- Same draws and balance, different reason for stopping.
#guard match pity.toPolicy.checkedResume stream 2 1 5 1 0 0 poor with
  | .error (.reason (some .limit) (some (.insufficient 3))) => true
  | _ => false

#guard (List.range 16).all fun seed => (List.range 3).all fun fuel =>
  let expected := pity.toPolicy.replay words fuel 5 3 seed 0
  let longer := pity.toPolicy.replay words (fuel+2) 5 3 seed 0
  (List.range 16).all fun other =>
    let candidate := pity.toPolicy.replay words fuel 5 3 other 0
    (pity.toPolicy.checkedResume words fuel 2 5 3 seed 0 candidate).toOption ==
      (if expected == candidate then some longer else none)

-- A long run stops at the first unpaid draw, without consuming another ticket.
private def paidSteps : AttemptPolicy Nat where
  goal := fun _ => false
  choose i _ _ := some ⟨1,⟨[(i+1,1),(i,1)],by simp⟩⟩

private def zeros : TicketSource Nat 2 := ⟨fun i => (0,i+1)⟩

#guard
  let n := 100000
  let empty := paidSteps.replay zeros 0 n (n+1) 0 0
  let full := paidSteps.resume zeros 1 n (n+1) empty
  let short := {full with trace := {full.trace with rows := full.trace.rows.take (n-1)}}
  full.last == ⟨n,n,n⟩ && full.reason == some (.insufficient 1) &&
    full.trace.state == n && full.trace.status == .complete && full.trace.rows.length == n &&
    full.trace.rows.head? == some ⟨⟨1,1,1⟩,0,1⟩ &&
    match paidSteps.checkedResume zeros 1 0 n (n+1) 0 0 short with
    | .error (.trace (.row i (some row) none)) => i == n-1 && row.outcome == full.last
    | _ => false

end GamelibTest.AttemptReplay
