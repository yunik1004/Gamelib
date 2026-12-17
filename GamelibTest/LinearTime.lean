import Gamelib.Verification.LinearTime
import Gamelib.Verification.Model.CTL

namespace GamelibTest.LinearTime
open Gamelib

private def waiting : Model Bool := ⟨[false,true],fun b => if b then [] else [false,true]⟩
private def eventual : LTL Bool := .eventually (.atom id)
private def forever : LTL Bool := .always (.atom id)
private def valid {S : Type} (r : Except TemporalError (Option (Lasso S))) :=
  match r with
  | .ok none => true
  | _ => false
private def refuted {S : Type} (r : Except TemporalError (Option (Lasso S))) :=
  match r with
  | .ok (some _) => true
  | _ => false

#guard refuted (waiting.countertrace false eventual)
#guard valid (waiting.countertrace true forever)
#guard valid (waiting.countertrace false (.implies (.weakFair (!·) id) eventual))
#guard valid (waiting.countertrace false (.next (.implies (.atom id) forever)))
#guard refuted (waiting.countertrace false (.next (.atom id)))
#guard valid (waiting.countertrace true (.next (.atom id)))
#guard valid (waiting.countertrace true (.atom id))
#guard refuted (waiting.countertrace false (.atom id))
#guard match waiting.countertrace false eventual 9 with
  | .error (.budget 10) => true
  | _ => false
#guard refuted (waiting.countertrace false eventual 10)

-- Two outgoing edges at state zero and one implicit self-loop at each dead end.
#guard
  let m : Model Nat := ⟨List.range 100000, fun s => if s == 0 then [1,2] else []⟩
  match m.countertrace 0 (.eventually (.atom (· == 2))) 400001 with
  | .error (.budget 400002) => true
  | _ => false

#guard match ({waiting with states := [true]}).countertrace false eventual with
  | .error .unknownStart => true
  | _ => false
#guard match ({waiting with states := [false]}).countertrace false eventual with
  | .error .invalidModel => true
  | _ => false

private def hub : Model Nat := ⟨[0,1,2],fun s => if s == 0 then [1,2] else [0]⟩
private def recur (i : Nat) : LTL Nat := .always (.eventually (.atom (· == i)))
-- The witness must visit both branches, so no simple cycle suffices.
#guard match hub.countertrace 0 (.neg (.both (recur 1) (recur 2))) with
  | .ok (some l) => l.loop.contains 1 && l.loop.contains 2
  | _ => false
#guard valid (hub.countertrace 0 (.implies (.strongFair (· == 0) (· == 1)) (recur 1)))
#guard refuted (hub.countertrace 0 (.implies (.weakFair (· == 0) (· == 1)) (recur 1)))
#guard valid (hub.countertrace 0 (.untilOp (.atom (· == 0)) (.atom (· != 0))))
#guard refuted (hub.countertrace 0 (.untilOp (.atom (· == 0)) (.atom (· == 1))))

private def agrees (mask : Nat) :=
  let nodes := [0,1,2]
  let m : Model Nat := ⟨nodes,fun i => nodes.filter fun j => mask.testBit (i*3+j)⟩
  let goal := fun i : Nat => i == 2
  let stay := fun i : Nat => i == 0
  let result := m.countertrace 0 (.untilOp (.atom stay) (.atom goal))
  match m.holds 0 (.au (.atom stay) (.atom goal)) with
  | some true => valid result
  | some false => refuted result
  | none => false
#guard (List.range 512).all agrees

end GamelibTest.LinearTime

namespace GamelibTest.Deterministic
open Gamelib
private def onePath (n : Nat) (back : Nat) :=
  let xs := List.range n
  let m : Model Nat := ⟨xs,fun i => [if i+1 < n then i+1 else back]⟩
  let run : Lasso Nat := ⟨xs.take back,back,xs.drop (back+1)⟩
  let p : LTL Nat := .atom (· == 0)
  let q : LTL Nat := .atom (fun i => i % 2 == 1)
  let formulas := [LTL.next (.next q), .eventually (.always q),
    .always (.eventually p), .untilOp (.next q) (.both (.neg p) q),
    .neg (.untilOp (.eventually q) (.always p)),
    .always (.implies p (.next (.eventually q)))]
  run.follows m && formulas.all fun f =>
    match m.countertrace 0 f with
    | .error _ => false
    | .ok witness => witness.isNone == run.holds f

#guard (List.range 6).all fun i => (List.range (i+1)).all (onePath (i+1))
end GamelibTest.Deterministic

namespace GamelibTest.Ranking
open Gamelib Gamelib.LTL.Tableau

private def chain : Model Nat := ⟨[0,1],fun i => if i == 0 then [1] else []⟩
private def goal : LTL Nat := .atom (· == 1)

example (run : Nat → Nat) (hr : chain.Run 0 run)
    (checked : chain.countertrace 0 goal.eventually = .ok none) :
    ∃ j ≥ 0, run j = 1 := by
  simpa [LTL.eventually_iff,goal,LTL.Holds] using chain.countertrace_complete checked run hr

-- Reject unranked roots, missing successors and a spurious constant rank.
#guard !(Certificate.mk (fun _ => none) id).verifies (compile goal) chain 0
#guard !(Certificate.mk (fun x => if x.1 == 0 then some 1 else none) id).verifies
  (compile goal) chain 0
#guard !(Certificate.mk (fun _ => some 0) id).verifies (compile goal) chain 0
#guard !(Certificate.mk (fun _ => some 0) (fun _ => 1)).verifies (compile goal) chain 0

-- Only the reachable component matters. State 2 can loop forever.
#guard match (Model.mk [0,1,2] (fun i => if i == 0 then [1,1] else [])).countertrace
    0 goal.eventually with
  | .ok none => true
  | _ => false

end GamelibTest.Ranking

namespace GamelibTest.Replay
open Gamelib

private def cycle : Lasso Nat := ⟨[0],1,[2,3]⟩
private def across : LTL Nat := .untilOp (.atom (· == 3)) (.atom (· == 1))
#guard cycle.evaluate across 3
#guard cycle.evaluate across 3000000
#guard !cycle.evaluate across 2
#guard !cycle.evaluate (.eventually (.atom (· == 0))) 1
#guard cycle.evaluate (.next (.atom (· == 1))) 3
#guard !cycle.follows (Model.mk [0,1,2,3] fun i => if i == 3 then [0] else [i+1])
#guard cycle.weakFair (· == 1) (· == 0)
#guard !cycle.strongFair (· == 1) (· == 0)

-- Compare the backward scan with branching-time evaluation on one-successor graphs.
private def agrees (n back : Nat) : Bool :=
  let xs := List.range n
  let m : Model Nat := ⟨xs,fun i => [if i+1 < n then i+1 else back]⟩
  let l : Lasso Nat := ⟨xs.take back,back,xs.drop (back+1)⟩
  let p : LTL Nat := .atom (· == back)
  let q : LTL Nat := .atom (fun i => i % 2 == 1)
  let formulas := [p.next, q.always.eventually, p.eventually.always,
    q.untilOp p, (p.next.untilOp q).untilOp (p.both q), q.implies p.next]
  formulas.all fun f =>
    match m.satisfying (f.onPositions id) with
    | none => false
    | some yes => xs.all fun i => yes.contains i == l.evaluate f i

#guard (List.range 6).all fun i => (List.range (i+1)).all (agrees (i+1))

example (m : Model Nat) (s : Nat) (p : LTL Nat) (l : Lasso Nat)
    (h : m.countertrace s p = .ok (some l)) : ∃ run, m.Run s run ∧ ¬p.Holds run 0 :=
  ⟨l.read,m.countertrace_run h⟩

end GamelibTest.Replay
