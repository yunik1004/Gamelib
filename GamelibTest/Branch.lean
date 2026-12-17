import Gamelib.Verification.Branch

open Gamelib
namespace BranchTest

def dialogue : Decision (Nat × String) (Change Nat String) := [
  onValue "ask" (· == (0,"ask")) ⟨0,["locked"]⟩,
  onValue "read" (· == (0,"read")) ⟨1,["clue"]⟩,
  onValue "ask" (·.2 == "ask") ⟨1,["answer"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨2,["late"]⟩,
  onValue "end" (· == (2,"leave")) ⟨3,["exit"]⟩
]

def inputs := ["ask","read","leave"]
#guard dialogue.branch 0 inputs 0 0 == .cutoff
#guard dialogue.branch 0 inputs 1 0 == .selected ["ask"]
#guard dialogue.branch 0 inputs 1 2 == .cutoff
#guard dialogue.branch 0 inputs 2 2 == .selected ["read","ask"]
#guard dialogue.branch 0 inputs 3 3 == .shadowed ["read","ask"]
#guard dialogue.branch 0 inputs 3 4 == .disabled
#guard dialogue.branch 0 inputs 0 5 == .unknownRow
#guard dialogue.branch 0 ["ask"] 2 2 == .shadowed ["ask"]
#guard dialogue.branch 0 [] 1 0 == .disabled
#guard dialogue.winner (1,"ask") == some 2
#guard (dialogue.explain (1,"ask")).map (fun (name,c) => (name,c.signals)) == some ("ask",["answer"])

def game := dialogue.system 0
#guard game.findTransition (fun _ _ c => c.signals.contains "answer") inputs 2 ==
  .found ["read","ask"]
#guard game.findTransition (fun _ _ _ => true) ["leave"] 2 == .unreachable

-- Row 2 loses the first prompt but wins after reading the clue.
#guard dialogue.blocker 0 2 ["ask"] == some 0
#guard dialogue.blocker 0 2 ["ask","read","ask"] == none
#guard dialogue.blocker 0 3 ["read","ask"] == some 2
#guard dialogue.blocker 0 3 ["ask"] == none
#guard dialogue.blocker 0 3 ["leave","read","ask"] == none
#guard dialogue.blocker 0 3 ["read","leave"] == none
#guard dialogue.blocker 0 3 [] == none
#guard dialogue.blocker 0 7 ["read","ask"] == none
#guard game.findTransition (dialogue.blocks 3 2) inputs 2 == .found ["read","ask"]
#guard game.findTransition (dialogue.blocks 3 0) inputs 2 == .unreachable

-- Different earlier rows can block the same fallback at different states.
def fallback := dialogue ++ [onValue "ask" (·.2 == "ask") ⟨0,["fallback"]⟩]
#guard fallback.branch 0 inputs 2 5 == .shadowed ["ask"]
#guard fallback.blocker 0 5 ["ask"] == some 0
#guard fallback.blocker 0 5 ["read","ask"] == some 2
#guard (fallback.system 0).findTransition (fallback.blocks 5 2) inputs 2 ==
  .found ["read","ask"]
#guard (fallback.system 0).findTransition (fallback.blocks 5 3) inputs 2 == .unreachable

private def graph (mask : Nat) : System Nat Nat Nat where
  initial := 0
  step s a := if mask.testBit (3*s+a) then some ⟨a,[3*s+a]⟩ else none

private def paths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun p => [0,1,2].map (p ++ [·])

-- A shortest setup visits each of the three states at most once.
private def checkGraph (mask : Nat) : Bool :=
  let m := graph mask
  let traces := ([1,2,3].flatMap paths).filterMap fun p =>
    (m.replay p).map fun out => (p,out.signals.getLast?)
  (List.range 9).all fun edge =>
    let expected := match traces.find? (·.2 == some edge) with
      | some (p,_) => RouteResult.found p
      | none => .unreachable
    m.findTransition (fun _ _ c => c.signals == [edge]) [0,1,2] 3 == expected

#guard (List.range 512).all checkGraph

private def score (s a : Nat) (_ : Change Nat Nat) := 3*s+a+1

-- The last signal encodes the final accepted edge. Rejections have no score.
#guard (List.range 512).all fun mask =>
  let m := graph mask
  ([0,1,2,3].flatMap paths).all fun path =>
    m.inspectLast 0 score path ==
      (m.replay path).map fun out => ((out.signals.getLast?).map (· + 1)).getD 0

-- Every edge has a shortest witness of at most three actions, including self-loops.
private def checkPeaks (mask : Nat) : Bool := Id.run do
  let m := graph mask
  let traces := ([0,1,2,3].flatMap paths).filterMap fun p =>
    (m.replay p).map fun out => (p, ((out.signals.getLast?).map (· + 1)).getD 0)
  for limit in [0,1,2,3] do
    let best := traces.foldl (fun b t =>
      if t.1.length ≤ limit && b.2 < t.2 then t else b) ([],0)
    let complete := traces.all fun t =>
      traces.any fun u => u.2 == t.2 && u.1.length ≤ limit
    let result := m.stepPeak 0 score [0,1,2] limit
    let (value,path) ← match result with
      | .exact v p => if complete then pure (v,p) else return false
      | .throughLimit v p => if complete then return false else pure (v,p)
      | .invalidCertificate => return false
    unless value == best.2 && path.length == best.1.length && traces.contains (path,value) do
      return false
  return true

example : (List.range 512).all checkPeaks = true := by native_decide

#guard (graph 511).stepPeak 10 score [0,1,2] 3 == .exact 10 []
#guard (graph 511).stepPeak 0 score [] 0 == .exact 0 []
#guard (graph 511).stepPeak 0 score [1,1] 2 == .exact 5 [1,1]
#guard (graph 0).stepPeak (-3 : Int) (fun _ _ _ => -1) [0] 0 == .exact (-3) []

#guard game.inspectLast [] (fun _ _ out => out.signals) ["read","ask"] == some ["answer"]
#guard game.inspectLast [] (fun _ _ out => out.signals) ["leave","read"] == none
#guard game.inspectLast [] (fun _ _ out => out.signals) ["read","leave"] == none
#guard (graph 511).inspectLast 0 score (List.replicate 10000 2) == some 9

end BranchTest
