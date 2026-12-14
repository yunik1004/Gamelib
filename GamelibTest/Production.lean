import Gamelib.Verification.Production
open Gamelib

namespace GamelibTest.Production

private def smelt : Exchange Nat := ⟨[(0,1),(0,2),(1,1)],[(2,1),(1,1)]⟩
private def salvage : Exchange Nat := ⟨[(2,1)],[(0,4)]⟩
private def costly : Exchange Nat := ⟨[(2,1),(1,1)],[(0,4)]⟩
private def start : Stock Nat := fun k => if k == 0 then 3 else if k == 1 then 1 else 0

-- The catalyst has to be present up front, even though it is returned.
#guard [0,1,2].map (Exchange.required [smelt,salvage]) == [3,1,0]
#guard [0,1,2].map (Exchange.required [salvage,smelt]) == [0,1,1]
#guard [0,1,2].map (Exchange.required [smelt,smelt]) == [6,1,0]
#guard (Exchange.run (fun _ => 0) [smelt,salvage]).isNone
#guard (Exchange.run start [smelt,salvage]).any fun s => s 0 == 4 && s 1 == 1
#guard Exchange.grows [smelt,salvage] start 0 [] [smelt,salvage]
#guard !Exchange.grows [smelt,costly] start 0 [] [smelt,costly]
#guard !Exchange.grows [smelt] start 0 [] [smelt,salvage]
#guard !Exchange.grows [smelt,salvage] start 1 [] [smelt,salvage]

#guard match Exchange.audit [smelt,salvage] start 2 with
  | .growth 0 [] cycle => cycle == [smelt,salvage]
  | _ => false
#guard match Exchange.audit [smelt,costly] start 3 with
  | .bounded cap => [0,1,2].map cap == [4,1,1]
  | _ => false
#guard match Exchange.audit [smelt,salvage] start 1 with
  | .stateLimit => true
  | _ => false
#guard !Exchange.closed [smelt,salvage] start [start]
#guard !Exchange.closed [] start []
#guard match Exchange.audit [] start 1 with
  | .bounded cap => cap 0 == 3
  | _ => false

private def unlock : Exchange Nat := ⟨[(3,1)],[(0,3),(1,1)]⟩
#guard match Exchange.audit [unlock,smelt,salvage] (fun i => if i == 3 then 1 else 0) 3 with
  | .growth 0 setup cycle => setup == [unlock] && cycle == [smelt,salvage]
  | _ => false

-- Two binary resources, two recipes. A step that increases the total in
-- this family cannot decrease either resource. Replay all words up to length three.
private def entries (bits : Nat) :=
  [false,true].filterMap fun k => if bits.testBit (if k then 1 else 0) then some (k,1) else none
private def recipe (code : Nat) : Exchange Bool := ⟨entries code,entries (code / 4)⟩

private def compareSmall (code : Nat) : Bool :=
  let rules := [recipe code,recipe (code / 16)]
  let init := Exchange.amount (entries (code / 256))
  let extend := fun paths => paths ++ paths.flatMap fun path => rules.map (· :: path)
  let paths := extend (extend (extend [[]]))
  let stocks := paths.filterMap (Exchange.run init)
  let large := stocks.any fun s => s false + s true > 2
  match Exchange.audit rules init 6 with
  | .growth k setup cycle => large && Exchange.grows rules init k setup cycle
  | .bounded cap => !large && [false,true].all fun k =>
      cap k == stocks.foldl (fun v s => max v (s k)) 0
  | _ => false

#guard (List.range 1024).all compareSmall

private def target := [(2,1),(0,1),(1,1)]
#guard Exchange.plan [smelt,salvage] start target 3 == .found [smelt,salvage,smelt]
#guard Exchange.plan [smelt,salvage] start target 2 == .cutoff
#guard Exchange.plan [smelt,salvage] start [(3,1)] 0 == .unreachable
#guard Exchange.plan [smelt] start [(0,3)] 0 == .found []
#guard Exchange.plan [smelt] start [(0,2),(0,2)] 1 == .unreachable
#guard Exchange.plan [smelt] (fun k => if k == 0 then 3 else 0) [(2,1)] 2 == .unreachable

-- Compare backward search with direct execution of every word through length three.
private def comparePlans (code : Nat) : Bool :=
  let rules := [recipe code,recipe (code / 16)]
  let init := Exchange.amount (entries (code / 256))
  let goal := entries (code / 1024)
  let meets := fun p => (Exchange.run init p).any fun s => goal.all fun (k,n) => n ≤ s k
  let extend := fun paths => paths.flatMap fun path => rules.map (· :: path)
  let pairs := extend (extend [[]])
  let paths := [[]] ++ extend [[]] ++ pairs ++ extend pairs
  match Exchange.plan rules init goal 3, paths.find? meets with
  | .found p, some q => meets p && p.length == q.length && p.all (rules.contains ·)
  | .unreachable, none | .cutoff, none => true
  | _, _ => false

#guard (List.range 4096).all comparePlans

end GamelibTest.Production
