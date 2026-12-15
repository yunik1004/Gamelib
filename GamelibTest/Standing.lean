import Gamelib.Simulation.Standing

namespace GamelibTest.Standing
open Gamelib

private def track : Standing Nat where
  low := -2
  initial := 0
  high := 3
  rise := 2
  weight := fun id => if id == 0 then -3 else if id == 1 then 3 else 1

#guard track.settle track.start [0,1,1] == ⟨0,[0,1]⟩
#guard track.settle (track.settle track.start [0,1]) [1] == ⟨0,[0,1]⟩
#guard track.settle ⟨3,[]⟩ [1] == ⟨3,[1]⟩
#guard track.settle ⟨-2,[]⟩ [0] == ⟨-2,[0]⟩
#guard (track.settle track.start [1,2,0]).level == 1
#guard (track.settle (track.settle track.start [1,2]) [0]).level == 1
#guard (track.settle (track.settle track.start [1]) [0]).level == 1

private abbrev Key := Nat × Nat × Bool
private def trust : Key := (1,2,true)
private def reverseTrust : Key := (2,1,true)
private def esteem : Key := (1,2,false)
private def game := Standing.system fun _ : Key => track
private def first := [(trust,0),(esteem,1),(trust,1),(reverseTrust,0),(esteem,1)]
private def second := [(trust,1),(trust,2),(reverseTrust,0)]

#guard match game.replay [first,second,first] with
  | none => false
  | some c =>
    c.state trust == ⟨1,[2,0,1]⟩ && c.state reverseTrust == ⟨-1,[0]⟩ &&
    c.state esteem == ⟨2,[1]⟩ && c.state (2,1,false) == track.start &&
    c.signals == [(esteem,⟨0,[1],3,2⟩),(reverseTrust,⟨0,[0],-3,-1⟩),(trust,⟨0,[2],1,1⟩)]

-- Compare four incoming IDs against a fixed enumeration of the cause catalog.
private def checkScene (n : Nat) : Bool :=
  let ids := List.range 4
  let scene := ids.map fun i => n / 4^i % 4
  let old := ids.filter fun i => n / (256 * 2^i) % 2 == 1
  let fresh := ids.filter fun i => scene.contains i && !old.contains i
  let net := (fresh.map track.weight).sum
  let delta := if net < 0 then -1 else if net > 1 then 2 else net
  (List.range 6).all fun i =>
    let level := (i : Int) - 2
    let endLevel := level + delta
    let result := track.settle ⟨level,old⟩ scene
    result.level == (if endLevel < -2 then -2 else if endLevel > 3 then 3 else endLevel) &&
      track.settle result scene == result && result.seen.length == old.length + fresh.length

#guard (List.range 4096).all checkScene

end GamelibTest.Standing
