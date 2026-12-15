import Gamelib.Core.ModifierFrontier

namespace GamelibTest.ModifierFrontier
open Gamelib Gamelib.Modifier

private def steps : List (Stage Nat) :=
  [[⟨0,[]⟩,⟨1,[.add 4]⟩,⟨2,[.add 2]⟩,⟨3,[.add 4]⟩,⟨4,[.add 4]⟩]]

private def price (c : Choice Nat) : List Gamelib.Modifier :=
  [.add (match c.id with | 0 => 0 | 1 | 4 => 3 | 2 => 5 | _ => 4)]

private def unbounded : Policy Unit Nat := Policy.unrestricted
private def pairs := unbounded.tradeoffs .maximize .minimize 8 0 price steps

#guard pairs.length == 2
#guard pairs.any (fun x => x.1 == 0 && x.2.value == 8)
#guard pairs.any (fun x => x.1 == 3 && x.2.value == 12)
#guard !pairs.any (fun x => x.1 == 0 && x.2.value == 12)
#guard (unbounded.tradeoffs .maximize .minimize 8 0 price [[]]).isEmpty
#guard (unbounded.tradeoffs .maximize .minimize 8 0 price []).map
  (fun x => (x.1,x.2.value)) == [(0,8)]

-- Discarding a slower option before its sign reversal would lose the optimum.
private def inversion := unbounded.tradeoffs .maximize .minimize 8 0 price
  (steps ++ [[⟨0,[.multiply (-1)]⟩]])
#guard inversion.map (fun x => (x.1,x.2.value)) == [(0,-8)]

private def exact : Policy Nat Nat :=
  { Policy.budget 1 (fun c => c.id) with accept := (· == 0) }
#guard (exact.tradeoffs .maximize .minimize 8 0 price steps).map
  (fun x => (x.1,x.2.value)) == [(3,12)]
#guard (exact.tradeoffs .maximize .minimize 8 0 price []).isEmpty

private def load (c : Choice Nat) : List Gamelib.Modifier :=
  if c.id == 2 then [.multiply (1/2)] else []
private def many := (unbounded.track 0 price).track 1 load
private def triple := many.frontier .maximize
  (fun a b => a.1.2 ≤ b.1.2 && a.2 ≤ b.2) 8 steps
#guard triple.length == 3
#guard triple.any fun (s,r) => r.value == 10 && s.1.2 == 5 && s.2 == 1/2
#guard triple.all fun (s,r) => many.finish? r == some s

private def objective (i : Nat) : Objective :=
  if i%2 == 0 then .minimize else .maximize

private def compareAll (i : Nat) : Bool :=
  let primary := objective i
  let secondary := objective (i/2)
  let upgrade := fun j =>
    [Choice.mk 0 [],Choice.mk 1 [.add (↑(j%4 : Nat) - 2)],Choice.mk 2 [.multiply (-1)]]
  let stages := [upgrade (i/4),upgrade (i/16),upgrade (i/64)]
  let cap := i/256
  let p := Policy.budget cap (fun c : Choice Nat => c.id)
  let all := (p.outcomes 2 stages).map fun r => (r.stat 1 price,r)
  let found := p.tradeoffs primary secondary 2 1 price stages
  let dominates := fun (x y : Rat × Result Nat) =>
    primary.prefers x.2.value y.2.value && secondary.prefers x.1 y.1
  found.all (fun x => all.contains x &&
    all.all (fun y => !dominates y x || dominates x y) &&
    (found.filter fun y => dominates y x).length == 1) &&
    all.all (fun x => found.any (fun y => dominates y x))

#guard (List.range 1792).all compareAll

private def long := (Policy.budget 4 (fun c : Choice Nat => c.id)).tradeoffs
  .maximize .minimize 0 0 price (List.replicate 500 [⟨0,[]⟩,⟨1,[.add 1]⟩])
#guard long.length == 5
#guard long.all fun (cost,r) => cost == r.value*3 && r.trace.length == 500

private def wide := (List.range 4096).map fun (i : Nat) => Choice.mk i [.add (i : Rat)]
#guard (Policy.unrestricted.tradeoffs .maximize .minimize 0 0 (·.changes) [wide]).length == 4096

end GamelibTest.ModifierFrontier
