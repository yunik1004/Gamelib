import Gamelib.Verification.Allocation

namespace GamelibTest.Navigation
open Gamelib

private def nodes := [0, 1, 2]
private def graph (mask : Nat) : Network Nat :=
  ⟨fun u => nodes.filter fun v => mask.testBit (3 * u + v)⟩

-- Enumerate walks without pruning or sharing the implementation's visited set.
private def walks (net : Network Nat) (src : Nat) : Nat → List Nat
  | 0 => [src]
  | n+1 => (walks net src n).flatMap net.neighbors

private def agreesWithWalks (net : Network Nat) (src limit : Nat) : Bool :=
  let expected := fun dst => (List.range (limit + 1)).find? fun n =>
    (walks net src n).contains dst
  let targets := [2, 1, 0, 1]
  nodes.all (fun dst => net.distance src dst limit == expected dst) &&
    net.unreachable src targets limit == targets.filter (fun dst => (expected dst).isNone)

-- All directed graphs on three nodes, including self-loops.
example : (List.range 512).all (fun mask =>
    nodes.all fun src => (List.range 4).all (agreesWithWalks (graph mask) src)) = true := by
  native_decide

-- Any reachable goal on three nodes has a simple path with at most two edges.
private def agreesWithRanks (net : Network Nat) (goal : Nat) : Bool :=
  let m := progressTo nodes net.neighbors (· == goal)
  m.faults == nodes.filter (fun n => (net.distance n goal 2).isNone)

example : (List.range 512).all (fun mask =>
    nodes.all (agreesWithRanks (graph mask))) = true := by native_decide

private def line : Network Nat := ⟨fun n => [n+1, n+1]⟩
#guard line.unreachable 0 [] 1 == []
#guard line.distance 0 10 9 == none
#guard line.distance 0 10 10 == some 10
#guard (perceive line 3 [⟨"b", 1, 2⟩, ⟨"a", 1, 2⟩]).map Stimulus.id == some "a"
#guard (perceive line 3 [⟨"a", 1, 1⟩, ⟨"b", 4, 5⟩]).isNone
#guard Memory.recall ⟨"sound", 10⟩ 9 == some "sound"
#guard Memory.recall ⟨"sound", 10⟩ 10 == none

private def gate : Gate Nat := ⟨[0], [1], [[2,3], [4]]⟩
#guard gate.opened [0,4] && gate.opened [0,2,3]
#guard !gate.opened [0,1,4] && !gate.opened [0,2] && !gate.opened [4]
private def edges : Transitions Nat Nat := [⟨0,1,2⟩, ⟨0,1,3⟩]
#guard !edges.deterministic && edges.step 0 1 == some 2
#guard edges.network.neighbors 0 == [2,3]

end GamelibTest.Navigation
