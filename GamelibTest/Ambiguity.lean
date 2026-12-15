import Gamelib.Verification.Ambiguity

namespace GamelibTest.Ambiguity
open Gamelib

private def menu : System Nat Nat Nat where
  initial := 0
  step s a := match s,a with
    | 0,0 => some ⟨1,[0]⟩
    | 1,1 => some ⟨2,[1,2]⟩
    | 1,2 => some ⟨3,[2,1]⟩
    | _,_ => none

private def buttons := [0,1,2]
private def sound : Observation Nat Nat Unit Nat := ⟨fun _ => (),fun n => [n]⟩
private def filtered : Observation Nat Nat Unit Nat :=
  ⟨fun _ => (),fun n => if n == 1 then [] else [n]⟩
private def screen : Observation Nat Nat Nat Unit := ⟨id,fun _ => []⟩

#guard sound.findAmbiguity menu buttons 3 == .unreachable
#guard screen.findAmbiguity menu buttons 3 == .unreachable
#guard filtered.findAmbiguity menu buttons 0 == .cutoff
#guard filtered.findAmbiguity menu buttons 1 == .cutoff
#guard filtered.findAmbiguity menu buttons 2 == .found [0] 1 2
#guard filtered.findAmbiguity menu [0,1,1] 2 == .cutoff
#guard filtered.findAmbiguity menu [0,1,1] 3 == .unreachable
#guard filtered.findAmbiguity menu [1,2] 1 == .unreachable
#guard filtered.ambiguity? menu buttons 0 == none
#guard filtered.ambiguity? menu [2,2,1] 1 == some (2,1)
#guard filtered.capture menu [0,1] == filtered.capture menu [0,2]
#guard filtered.capture menu [1] == none

-- Enumerate every two-state binary system. Each step rejects or chooses
-- one of two destinations and one of two events. Any reachable state has
-- a setup of length at most one, so two inputs suffice to expose a collision.
private def graph (code : Nat) : System Bool Bool Bool where
  initial := false
  step s a :=
    let op := code / 5^(2*s.toNat + a.toNat) % 5
    if op == 0 then none else some ⟨op > 2,[op % 2 == 0]⟩

private def compare (view : Observation Bool Bool Bool Bool) : Bool := Id.run do
  let keys := [false,true]
  let candidates := (keys.map fun k => [k]) ++ keys.flatMap fun k => keys.map fun j => [k,j]
  for code in [:625] do
    let game := graph code
    let logs := candidates.filterMap fun xs =>
      (view.capture game xs).map fun recording => (xs,recording)
    let expected := logs.find? fun x => logs.any fun y => x.1 != y.1 && x.2 == y.2
    match view.findAmbiguity game keys 2,expected with
    | .unreachable,none => pure ()
    | .found setup a b,some (xs,_) =>
      if setup.length+1 != xs.length || a == b then return false
      let some first := view.capture game (setup ++ [a]) | return false
      if view.capture game (setup ++ [b]) != some first then return false
    | _,_ => return false
  return true

#guard compare ⟨id,fun b => [b]⟩
#guard compare ⟨fun _ => false,fun b => [b]⟩
#guard compare ⟨id,fun _ => []⟩

end GamelibTest.Ambiguity
