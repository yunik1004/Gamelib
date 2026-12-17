import Gamelib.Logic.Contract
import Gamelib.Simulation.Dynamics
import Gamelib.Verification.Search
import Gamelib.Verification.Reachability
import Gamelib.Logic.Unlock

namespace GamelibTest.Search
open Gamelib

private def circle : List (Unlock Nat) := [⟨[1],2⟩,⟨[2],1⟩,⟨[2],3⟩]
#guard Unlock.blocked circle [] == [(2,[1]),(1,[2]),(3,[2])]
#guard Unlock.closure circle [1,1] == [1,2,3]
#guard Unlock.blocked (circle ++ [⟨[],1⟩]) [] == []
example : ¬Unlock.Obtainable circle [] 3 :=
  Unlock.unreachable circle [] [] (by simp) (by decide) (by decide)

private def rules : List (Check Nat) :=
  [⟨"not zero",(· != 0)⟩,⟨"not one",(· != 1)⟩,⟨"not two",(· != 2)⟩]
#guard Check.solution rules [0,1,2,3] == some 3
example : ¬ ∃ s ∈ [0,1,2], ∀ r ∈ rules, r.test s = true :=
  (Check.inconsistent_iff ..).mp (by decide)

private def counter (limit : Nat) : Gamelib.System Nat Bool Nat :=
  ⟨0,fun s advance => if !advance then some ⟨s,[0]⟩
    else if s < limit then some ⟨s+1,[s+1]⟩ else none⟩

-- Each accepted input emits one signal, including a wait at the limit.
example (limit : Nat) {path : List Bool} {out : Change Nat Nat}
    (ok : (counter limit).replay path = some out) : out.signals.length = path.length := by
  refine (counter limit).runFrom_induct (fun _ xs c => c.signals.length = xs.length)
    (fun _ _ => rfl) ?_ .start ok
  intro s _ a first step rest last _ ih
  cases a <;> simp [counter] at step
  · subst first
    simp [ih]
  · obtain ⟨_,rfl⟩ := step
    simp [ih]

#guard ((counter 1).replay []).map Change.signals == some []
#guard ((counter 1).replay [true,false]).map Change.signals == some [1,0]
#guard ((counter 1).replay [true,true]).isNone

#guard (counter 3).endpointBy (fun _ => []) 1 [] == some 1
#guard (counter 3).endpointBy (fun _ => [true]) 2 [true,true] == none
#guard (counter 3).endpointBy (fun s => if s == 1 then [] else [true]) 0 [true,true] == none

private def over (s : Nat) := if s > 1 then some (s-1) else none
#guard (counter 3).findStateIssue over [false,true] 1 == .cutoff
#guard (counter 3).findStateIssue over [false,true] 2 == .found [true,true] 2 1
#guard (counter 1).findStateIssue over [true] 3 == .unreachable
#guard (counter 0).findStateIssue (fun s => some (s+3)) [] 0 == .found [] 0 3
#guard (counter 3).findStateIssueBy over (fun s => if s == 1 then [] else [true]) 3 ==
  .unreachable

#guard (RouteReport.invalidCertificate : RouteReport Nat Bool Nat).map Nat.succ == .invalidCertificate
#guard ((counter 0).findStateIssue (fun s => some (s+3)) [] 0).diagnostic == some 3
#guard ((counter 1).findStateIssue over [true] 3).diagnostic == none

-- All directed graphs on three states. The same edges can be enforced in
-- the local choice list or in the transition function of a fixed search.
private def localSearch (n : Nat) :=
  let states := [0,1,2]
  let available := fun s : Nat => states.filter fun t => (n/4).testBit (3*s+t)
  let walk : Gamelib.System Nat Nat Empty := ⟨0,fun _ t => some ⟨t,[]⟩⟩
  let gated : Gamelib.System Nat Nat Empty :=
    ⟨0,fun s t => if t ∈ available s then some ⟨t,[]⟩ else none⟩
  let issue := fun s : Nat => if s == 2 then some "full" else none
  let report := walk.findStateIssueBy issue available (n%4)
  let route := gated.findRoute states (n%4) (· == 2)
  let localBoard := walk.exploreBy available (n%4)
  let fixedBoard := gated.explore states (n%4)
  let (board,depth) := walk.exploreDepthsBy available (n%4)
  board.complete == localBoard.complete &&
    (states.all fun t => board.route t == localBoard.route t &&
      depth[t]? == (localBoard.route t).map List.length) &&
    walk.excludesBy available (fun _ => false) (some (n%4+1)) depth &&
    localBoard.complete == fixedBoard.complete &&
    (states.all fun t => localBoard.route t == fixedBoard.route t) &&
    walk.routeToBy available (n%4) (· == 2) == gated.routeTo states (n%4) (· == 2) &&
    (states.all fun a => states.all fun b =>
      walk.endpointBy available 0 [a,b] == gated.endpoint 0 [a,b]) &&
    walk.findRouteBy available (n%4) (· == 2) == route &&
    report.map String.length == walk.findStateIssueBy (fun s => (issue s).map String.length) available (n%4) &&
    report.map String.length == gated.findStateIssue (fun s => (issue s).map String.length) states (n%4) &&
    report.route == route && report == gated.findStateIssue issue states (n%4)

#guard (List.range 2048).all localSearch
#guard (counter 3).findRouteBy (fun s => if s == 1 then [] else [true]) 5 (· == 2) == .unreachable
#guard (counter 3).findRouteBy (fun _ => []) 0 (· == 0) == .found []
#guard (counter 3).findRouteBy (fun _ => [true,true]) 5 (· == 4) == .unreachable

private def forward (s : Nat) := if s < 3 then [true,false] else [false]

private theorem forward_covers (s : Nat) (_ : (counter 3).Reachable s) (a : Bool)
    (c : Change Nat Nat) (step : (counter 3).step s a = some c) : a ∈ forward s := by
  cases a <;> by_cases h : s < 3 <;> simp [counter,forward,h] at step ⊢

example (s : Nat) (seen : (counter 3).Reachable s) : s ≠ 4 := by
  have h : (counter 3).findRouteBy forward 3 (· == 4) = .unreachable := by native_decide
  simpa using (counter 3).findRouteBy_unreachable h forward_covers seen

example (path : List Bool) (out : Change Nat Nat) (run : (counter 3).replay path = some out)
    (hit : out.state = 3) : 2 < path.length := by
  have h : (counter 3).findRouteBy forward 2 (· == 3) = .cutoff := by native_decide
  exact (counter 3).findRouteBy_sound_of_coverage h forward_covers path ⟨out,run,by simp [hit]⟩

#guard (counter 3).findRouteBy forward 3 (· == 3) == .found [true,true,true]
#guard (counter 3).findRouteBy (fun s => if s == 2 then [] else forward s) 3 (· == 3) ==
  .unreachable
#guard (counter 3).endpoint 0 [true,true,true] == some 3

private def throughTwo := ((counter 3).exploreDepthsBy forward 2).2
#guard (counter 3).excludesBy forward (· == 3) (some 3) throughTwo
#guard !(counter 3).excludesBy forward (· == 3) (some 4) throughTwo
#guard !(counter 3).excludesBy forward (· == 3) none throughTwo

private def pairSystem := (counter 2).sync (counter 3)
private def safe : Check Nat := ⟨"capacity",(· < 2)⟩
private def checks : List (Check (Nat × Nat)) := [safe.on Prod.snd]
#guard ((counter 2).disagreement (counter 3) [false,true] 1).isNone
#guard (counter 2).disagreement (counter 3) [false,true] 2 == some ([true,true],true)
#guard (pairSystem.replay [true,true,true]).isNone
#guard (pairSystem.violation [false,true] 1 checks).isNone
#guard (pairSystem.violation [false,true] 4 checks).map Trace.actions == some [true,true]
#guard ((counter 2).violation [] 0 [⟨"start",fun _ => false⟩]).map Trace.actions == some []
#guard (Check.failures [safe.when (· != 2)] 2).isEmpty
#guard ((counter 1).counterexample [true,false] 2
  (fun t => t.outcome.signals != [0,1])).map Trace.actions == some [false,true]

private def limit : Contract Nat Bool Nat := ⟨"cap",fun _ _ out => out.state ≤ 1⟩
#guard ((counter 2).breach [false,true] 3 [limit]).map
  (fun (xs,f) => (xs,f.index,f.violations)) == some ([true,true],2,["cap"])

-- Compare against direct enumeration without using the search frontier.
private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [false,true].flatMap fun a => (words n).map (a :: ·)
private def direct (cap goal bound : Nat) :=
  ((List.range (bound+1)).flatMap words).find? fun xs =>
    ((counter cap).replay xs).any fun out => out.state == goal
example : (List.range 5).all (fun cap => (List.range 6).all fun goal =>
    (List.range 6).all fun bound =>
      (((counter cap).counterexample [false,true] bound (·.outcome.state != goal)).map
        Trace.actions == direct cap goal bound)) = true := by native_decide

-- Every input must match the next sequence number. Two signals per input
-- expose both within-step and across-step ordering mistakes.
private def stream : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => if a == s then some ⟨s+1,[2*s,2*s+1]⟩ else none⟩

private def digits (n e : Nat) := 10*n + e
#guard stream.foldSignals digits 1 9 [] == some (1,9)
#guard stream.foldSignals digits 1 9 [1,2] == some (3,92345)
#guard stream.foldSignals digits 1 9 [1,3,2] == none
#guard (stream.foldSignals digits 1 9 [1]).bind
  (fun (s,v) => stream.foldSignals digits s v [2]) == some (3,92345)
#guard (stream.replay (List.range 100000)).any fun out =>
  out.state == 100000 && out.signals == List.range 200000
#guard stream.foldSignals (· + ·) 0 0 (List.range 100000) == some (100000,19999900000)
#guard (stream.replay (List.range 100000 ++ [0])).isNone
#guard (stream.foldSignals (· + ·) 0 0 (List.range 100000 ++ [0])).isNone

-- Construct the expected event log independently of both replay and prediction.
private def bursts : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => if a == s then some ⟨s+1,List.range' (5*s) (s%5)⟩ else none⟩

private def packet := List.range' 13 100000
#guard (bursts.runFrom 13 packet).any fun out =>
  out.state == 100013 && out.signals == packet.flatMap (fun s => List.range' (5*s) (s%5))
#guard (bursts.runFrom 13 (0 :: packet)).isNone
#guard (bursts.runFrom 13 (packet ++ [0])).isNone

private def untilTwo : Contract Nat Nat Nat := ⟨"limit",fun _ a _ => a < 2⟩
private def noFour : Contract Nat Nat Nat := .emits "four" (· == 4) 0
private def streamRules := [untilTwo,noFour]

#guard match stream.monitorFold streamRules digits 9 [0,1,2,0] with
  | .error (f,total) => total == 90123 && f.index == 3 && f.before == 2 &&
      f.action == 2 && f.violations == ["limit","four"] &&
      f.outcome.any (fun c => c.state == 3 && c.signals == [4,5])
  | _ => false
#guard match stream.monitorFoldFrom streamRules digits 12 1 9 [1,0,2] with
  | .error (f,total) => total == 923 && f.index == 13 && f.before == 2 &&
      f.action == 0 && f.violations.isEmpty && f.outcome.isNone
  | _ => false
#guard match stream.monitorFoldFrom streamRules digits 2 1 901 [1,2] with
  | .error (f,total) => total == 90123 && f.index == 3 && f.violations == ["limit","four"]
  | _ => false
#guard (stream.monitorFold streamRules digits 9 []).toOption == some (0,9)
#guard (stream.monitorFold streamRules digits 9 [0,1]).toOption == some (2,90123)
#guard match stream.monitorFold streamRules digits 9 [1] with
  | .error (f,total) => total == 9 && f.index == 1 && f.outcome.isNone
  | _ => false
#guard match stream.monitorFold [] (· + ·) 0 (List.range 100000 ++ [0]) with
  | .error (f,total) => total == 19999900000 && f.index == 100001 && f.before == 100000
  | _ => false
#guard (stream.monitor [] (List.range 100000)).toOption.any fun c =>
  c.state == 100000 && c.signals == List.range 200000

#guard (counter 2).findBreach [false,true] 1 [limit] == .cutoff
#guard (counter 2).findBreach [false,true] 2 [limit] == .found [true,true]
#guard (counter 2).findBreach [false] 1 [limit] == .unreachable
#guard (counter 1).findBreach [false,true] 1 [limit] == .unreachable
#guard stream.findBreach [0,1,2,3] 3 streamRules == .found [0,1,2]
#guard stream.findBreach [1] 0 streamRules == .unreachable
#guard stream.findBreach [] 0 streamRules == .unreachable

-- Each of the four state/input pairs can reject or move to either state.
-- Compare with the original trace enumeration for every rule mask.
private def compareBreach (code mask : Nat) :=
  let game : Gamelib.System Bool Bool Nat := ⟨false,fun s a =>
    let slot := 2*s.toNat + a.toNat
    match code / 3^slot % 3 with
    | 0 => none
    | n => some ⟨n == 2,[slot]⟩⟩
  let rule : Contract Bool Bool Nat := ⟨"slot",fun _ _ c => c.signals.all mask.testBit⟩
  let choices := [true,false]
  let expected := game.breach choices 2 [rule]
  match game.findBreach choices 2 [rule] with
  | .found path =>
    expected.any (fun (pair : List Bool × Failure Bool Bool Nat) => pair.1.length == path.length) && (game.replay path).isSome &&
      match game.monitor [rule] path with
      | .error f => f.index == path.length && f.violations == ["slot"] && f.outcome.isSome
      | _ => false
  | .unreachable => expected.isNone
  | _ => false

#guard (List.range 81).all fun code => (List.range 16).all (compareBreach code)

-- Three actions converge on the next state, while the fourth stays put.
private def converging : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => some ⟨if a == 0 then s else min 1000 (s+1),[a]⟩⟩
#guard converging.findBreach [0,1,2,3] 1000 [Contract.nondecreasing "progress" id] ==
  .unreachable
#guard converging.findBreach [0,1,2,3] 1000 [⟨"last",fun s a _ => s != 999 || a != 3⟩] ==
  .found (List.replicate 999 1 ++ [3])

-- Only the exact reference is excluded. A prefix, an extension and a
-- different input that converges on the same state are all admissible.
#guard (counter 2).otherRoute [true,true] [true] 2 (· == 1) == .found [true]
#guard (counter 2).otherRoute [true] [true] 2 (· == 2) == .found [true,true]
#guard (counter 2).otherRoute [true] [true] 2 (· == 1) == .unreachable
#guard (counter 2).otherRoute [true] [true,false] 1 (· == 1) == .cutoff
#guard (counter 2).otherRoute [true] [true,false] 2 (· == 1) == .found [true,false]
#guard (counter 2).otherRoute [] [false] 1 (· == 0) == .found [false]
#guard (counter 2).otherRoute [false] [] 0 (· == 0) == .found []
#guard converging.otherRoute [1] [1,2] 1 (· == 1) == .found [2]

end GamelibTest.Search
