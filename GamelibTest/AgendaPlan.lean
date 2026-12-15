import Gamelib.Time.AgendaPlan

namespace GamelibTest.AgendaPlan
open Gamelib Agenda

private def day : Agenda Nat Nat where
  fromTick := 2
  travel _ a b := some (if a == b then 0 else 1)

private def visit (t : Nat) (p := 0) : Visit Nat Nat :=
  ⟨⟨t,t+1,by omega⟩,p,[0]⟩

private def req (id : Nat) (times : List Nat) : Request Nat Nat Nat :=
  ⟨id,times.map fun t => visit t⟩

private def required : Policy Nat Nat Nat := {cancel := fun _ => none}
private def old := [(8,visit 1 1),(9,visit 6)]
private def slots (picks : List (Pick Nat Nat Nat)) :=
  picks.map fun p => (p.1,p.2.map fun v => v.slot.start)

#guard match day.optimize old {} [req 0 [2,3,4],req 1 [3]] with
  | some (xs,0) => slots xs == [(0,some 4),(1,some 3)] &&
    (day.timetable old xs).map Prod.fst == [8,0,1]
  | _ => false

#guard (day.optimize old required [req 1 [2]]).isNone
#guard (day.optimize old required [req 8 [4]]).isNone
#guard (day.optimize old required [req 1 [4],req 1 [5]]).isNone
#guard (day.optimize old required [req 1 []]).isNone
#guard (day.optimize old {} []).map Prod.snd == some 0
#guard (day.optimize old {} [req 1 []]).map Prod.snd == some 1

private def conflict := [req 0 [3,4],req 1 [3,4],req 2 [5],req 3 [3,4]]
#guard (day.isolate old required conflict).map (List.map Request.id) == some [0,1,3]
#guard (day.isolate old {} conflict).isNone
#guard (day.isolate [(1,visit 0),(2,visit 0)] required conflict).map List.length == some 0

-- Enumerate the Cartesian product in declaration order. Zero means cancelled.
private def check (mask mandatory : Nat) : Bool :=
  let times := fun i => [2,3,4].filter fun t => mask.testBit (i*3+t-2)
  let choices := fun i => times i ++ if mandatory.testBit i then [] else [0]
  let price := fun (i t : Nat) => if t == 0 then i+1 else t-2
  let policy : Policy Nat Nat Nat :=
    {cancel := fun i => if mandatory.testBit i then none else some (i+1)
     cost := fun _ v => v.slot.start-2}
  let candidates := (choices 0).flatMap fun a => (choices 1).flatMap fun b =>
    (choices 2).filterMap fun c =>
      if (a != 0 && (a == b || a == c)) || (b != 0 && b == c) then none
      else some ([a,b,c],price 0 a + price 1 b + price 2 c)
  let best := candidates.foldl (fun (acc : Option (List Nat × Nat)) x =>
    if acc.all (fun y => x.2 < y.2) then some x else acc) none
  let requests := [0,1,2].map fun i => req i (times i)
  let result := (day.optimize [] policy requests).map fun (xs,n) =>
    (xs.map (fun p => (p.2.map fun v => v.slot.start).getD 0),n)
  let grouped := (day.optimizeGroups [] policy requests).map fun (xs,n) =>
    (xs.map (fun p => (p.2.map fun v => v.slot.start).getD 0),n)
  best == grouped && best == result && (day.isolate [] policy requests).isSome == result.isNone

#guard (List.range 512).all fun mask => (List.range 8).all (check mask)

-- Interleave the two requests for each of 50 independent rooms.
private def paired : List (Request Nat Nat Nat) :=
  (List.range 100).map fun i => ⟨i,[⟨⟨2,3,by decide⟩,0,[i%50]⟩]⟩

#guard match day.optimizeGroups [] {} paired with
  | some (xs,50) =>
    xs.map Prod.fst == List.range 100 && xs.all fun (id,v) => v.isSome == (id < 50)
  | _ => false

end GamelibTest.AgendaPlan
