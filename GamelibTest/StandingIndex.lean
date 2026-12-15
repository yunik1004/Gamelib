import Gamelib.Simulation.StandingIndex

namespace GamelibTest.StandingIndex
open Gamelib Standing

private def rules (k : Nat) : Standing Nat where
  low := -1
  initial := 0
  high := if k == 0 then 1 else 2
  bounds := by split <;> decide
  weight := fun c => if c % 2 == 0 then 1 else -1

private def load := Index.load? rules
#guard (load []).isSome
#guard (load [(1,⟨2,[1,2]⟩)]).isSome
#guard (load [(0,⟨2,[]⟩)]).isNone
#guard (load [(1,⟨-2,[]⟩)]).isNone
#guard (load [(1,⟨1,[3,4,3]⟩)]).isNone
#guard (load [(0,⟨0,[]⟩),(1,⟨0,[]⟩),(0,⟨0,[]⟩)]).isNone

private def fast := Index.system rules
private def slow := Standing.system rules

-- Silent cancellation and saturation must consume causes across a save boundary.
#guard match fast.replay [[(0,0),(1,2),(1,3)],[(0,2)]] with
  | none => false
  | some c =>
    c.signals.length == 1 && c.state.save.length == 2 &&
    match (load c.state.save.reverse).bind fun t =>
        fast.runFrom t [[(0,1)],[(0,2),(1,2)]] with
    | none => false
    | some d =>
      d.state.read 0 == ⟨0,[1,2,0]⟩ && d.state.read 1 == ⟨0,[2,3]⟩ &&
      d.state.read 2 == (rules 2).start && d.signals == [(0,⟨1,[1],-1,0⟩)]

private def check (n : Nat) : Bool :=
  let catalog : List (List (Nat × Nat)) :=
    [[],[(0,0)],[(1,1)],[(0,0),(1,2)],[(0,0),(0,1)],[(1,0),(1,0),(0,3)]]
  let scenes := (List.range 4).map fun i => catalog[n / 6^i % 6]?.getD []
  match slow.replay scenes with
  | none => false
  | some ref =>
    (List.range 5).all fun i =>
      match fast.replay (scenes.take i) with
      | none => false
      | some before =>
        match (load before.state.save).bind fun t => fast.runFrom t (scenes.drop i) with
        | none => false
        | some after =>
          before.signals ++ after.signals == ref.signals &&
          [0,1,2].all fun k => after.state.read k == ref.state k

#guard (List.range 1296).all check

#guard match fast.replay (List.replicate 20000 [(1,0)]) with
  | none => false
  | some c => c.state.read 1 == ⟨1,[0]⟩ && c.signals.length == 1 && c.state.save.length == 1

end GamelibTest.StandingIndex
