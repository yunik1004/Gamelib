import Gamelib.Time.Agenda

namespace GamelibTest.Agenda
open Gamelib Agenda

private def plan : Agenda Nat Nat where
  fromTick := 3
  travel r a b := if r == 0 || a == b then some 0 else if a < b then some 2 else none

private def visit (t p : Nat) (rs : List Nat := [1]) : Visit Nat Nat :=
  ⟨⟨t,t+1,by omega⟩,p,rs⟩

private def old : List (Entry Nat Nat Nat) := [(1,visit 2 0),(2,visit 3 0)]
private def agenda : List (Request Nat Nat Nat) :=
  [⟨3,[visit 3 0 [1,2]]⟩,⟨2,[visit 2 0,visit 3 0,visit 5 1,visit 6 1]⟩,
   ⟨4,[visit 7 0]⟩,⟨3,[visit 9 2 [0]]⟩,⟨5,[]⟩]

#guard match plan.revise old agenda with
  | none => false
  | some c =>
    c.state.map (fun (id,v) => (id,v.slot.start)) == [(1,2),(3,3),(2,6)] &&
    c.signals.map Decision.id == [3,2,4,3,5] &&
    c.signals.map Decision.skipped ==
      [[],[.frozen,.conflict 3 1,.conflict 3 1],[.conflict 2 1],[.duplicate 3],[]] &&
    c.signals.map (fun d => d.chosen.isSome) == [true,true,false,false,false]

#guard (plan.revise [(1,visit 2 0),(2,visit 2 1)] []).isNone
#guard (plan.revise [(1,visit 1 0),(1,visit 2 0)] []).isNone
#guard plan.issue [(1,visit 5 0 [0])] 2 (visit 5 1 [2,0]) == some (.conflict 1 0)
#guard plan.issue [(1,visit 5 0 [0])] 2 (visit 6 1 [2,0]) == none
#guard plan.issue [(1,visit 5 0)] 2 (visit 5 0 [2]) == none
#guard plan.issue [(1,visit 6 1)] 2 (visit 3 0) == none
#guard plan.issue [(1,visit 6 1)] 2 (visit 4 0) == some (.conflict 1 1)

-- Compare a preferred placement with a direct scan of legal start times.
private def check (occupied place target cutoff : Nat) : Bool :=
  let scheduler := {plan with fromTick := cutoff}
  let accepted := [(0,visit occupied place)]
  let times := (List.range 9).reverse
  let choices := times.map fun t => visit t 1
  let req : Request Nat Nat Nat := ⟨1,choices⟩
  let d := scheduler.decideRequest accepted (req.prefer (Visit.shift target))
  let legal := times.filter fun t =>
    cutoff ≤ t && if place == 1 then t != occupied
      else if place == 0 then occupied+3 ≤ t else t+3 ≤ occupied
  let distance := fun t : Nat => max target t - min target t
  match d.chosen with
  | none => legal.isEmpty && d.skipped.length == times.length
  | some v =>
    let t := v.slot.start
    legal.contains t && legal.all fun u => distance t < distance u ||
      (distance t == distance u && t ≥ u)

#guard (List.range 9).all fun t => (List.range 3).all fun place =>
  (List.range 9).all fun target => (List.range 10).all (check t place target)

end GamelibTest.Agenda
