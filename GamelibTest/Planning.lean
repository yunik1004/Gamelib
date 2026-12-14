import Gamelib.AI.Planning
import Gamelib.Verification.Search

namespace GamelibTest.Planning
open Gamelib

private def line : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s d => if s+d ≤ 10000 then some ⟨s+d,[]⟩ else none⟩
private def move : Behavior Nat Nat :=
  Behavior.utility [2,1,3] fun _ d => if d == 3 then none else some (-2)
private def tree := Behavior.selector [
  Behavior.sequence [Behavior.condition (· == 0),move],fun _ => .running 1]
#guard tree 0 == .running 2 && tree 1 == .running 1
#guard Behavior.shadowed [move,tree] [0,1] == [1]
#guard line.invalidActions tree [0,1,9999,10000] == [(10000,1)]
#guard line.plan [1,2] 3 2 == some [1,2]
#guard line.routeTo [1,2] 2 (· ≥ 5) == none
#guard line.routeTo [] 0 (· == 0) == some []
#guard !(line.explore [1] 0).complete
#guard (line.explore [0,1,1] 10000).complete
#guard (line.explore [0,1,1] 10000).paths.size == 10001
#guard (line.explore [1] 3).violations ⟨"bound",(· < 3)⟩ == [(3,[1,1,1])]

private def graph (mask : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if mask.testBit (3*s+a) then some ⟨a,[]⟩ else none⟩
#guard (List.range 512).all fun mask =>
  let m := graph mask
  let actions := [0,1,2]
  let reached := m.explore actions 2
  reached.complete && actions.all fun g =>
    let path := (m.counterexample actions 2 (fun t => t.outcome.state != g)).map Trace.actions
    reached.route g == path && m.plan actions g 2 == path

#guard line.findRoute [] 0 (· == 0) == .found []
#guard line.findRoute [] 0 (· == 1) == .unreachable
#guard line.findRoute [0] 0 (· == 1) == .unreachable
#guard line.findRoute [1] 0 (· == 1) == .cutoff
#guard line.findRoute [2,1,2] 2 (· == 3) == .found [2,1]
#guard line.findRoute [1,2] 2 (· == 3) == .found [1,2]
#guard line.findRoute [1] 10000 (· == 10000) == .found (List.replicate 10000 1)
#guard line.findRoute [1] 10000 (· == 10001) == .unreachable

-- Incomplete closure, inflated distance, wrong initial rank and a goal inside the region.
#guard !line.excludes [1] (· == 5) none (Std.HashMap.ofList [(0,0)])
#guard !line.excludes [1] (· == 1) (some 2) (Std.HashMap.ofList [(0,0),(1,2)])
#guard !line.excludes [] (· == 1) none (Std.HashMap.ofList [(0,1)])
#guard !line.excludes [1] (· == 1) (some 2) (Std.HashMap.ofList [(0,0),(1,1)])
#guard line.excludes [1] (· == 1) (some 1) (Std.HashMap.ofList [(0,0)])

-- Compare all depth limits up to the diameter with explicit history enumeration.
private def checkDepths (mask : Nat) : Bool := Id.run do
  let m := graph mask
  let actions : List Nat := [0,1,2]
  let paths := [[]] ++ (actions.map fun a => [a]) ++ (actions.flatMap fun a => actions.map fun b => [a,b])
  let pathsTo := actions.map fun g => paths.find? fun path => (m.replay path).any fun out => out.state == g
  for limit in actions do
    let more := pathsTo.any fun path => path.any fun p => p.length > limit
    -- Compare the peak and its shortest witness with every path through the limit.
    let eligible := paths.filter fun xs => xs.length ≤ limit
    let scores := eligible.filterMap fun xs => (m.replay xs).map (fun out => out.state)
    let best := scores.foldl max 0
    let witness := eligible.find? fun xs => (m.replay xs).any fun out => out.state == best
    let some path := witness | return false
    let expectedPeak := if more then PeakResult.throughLimit best path else .exact best path
    if m.peak actions limit id != expectedPeak then return false
    for g in actions do
      let expected := match pathsTo[g]?.join with
        | some path => if path.length ≤ limit then RouteResult.found path else .cutoff
        | none => if more then .cutoff else .unreachable
      if m.findRoute actions limit (· == g) != expected then return false
  return true
#guard (List.range 512).all checkDepths

example (path : List Nat) (h : line.findRoute [1,2] 3 (· == 5) = .found path) :
    line.Reaches [1,2] (· == 5) path ∧ path.length ≤ 3 ∧
      ∀ other, line.Reaches [1,2] (· == 5) other → path.length ≤ other.length :=
  line.findRoute_sound h

#guard line.peak [] 0 id == .exact 0 []
#guard line.peak [1] 0 id == .throughLimit 0 []
#guard line.peak [1,2] 2 id == .throughLimit 4 [2,2]
#guard line.peak [1,2] 4 (fun s => min s 2) == .throughLimit 2 [2]
#guard line.peak [1,2] 4 (fun s => -(Int.ofNat s) - 1) == .throughLimit (-1) []
#guard line.peak [1] 10000 id == .exact 10000 (List.replicate 10000 1)

end GamelibTest.Planning
