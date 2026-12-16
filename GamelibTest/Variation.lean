import Gamelib.Core.Variation

namespace GamelibTest.Variation
open Gamelib

private def old : Distribution String :=
  ⟨[("ruby",1),("coin",8),("opal",1),("map",0)],by decide⟩
private def next : Distribution String :=
  ⟨[("opal",0),("ruby",1),("opal",2),("coin",6),("ruby",1)],by decide⟩
private def rescaled : Distribution String :=
  ⟨[("coin",16),("opal",2),("ruby",2)],by decide⟩

#guard old.totalVariation rescaled == 0
#guard old.draw? 0 != rescaled.draw? 0
#guard old.increases next == ["opal","ruby"]
#guard next.increases old == ["coin"]
#guard old.totalVariation next == 1/5
#guard old.totalVariation next > 1/6
#guard old.totalVariation (.certain "map") == 1
#guard (old.map (fun _ => ())).totalVariation (next.map (fun _ => ())) == 0

private def bonus (s : String) : Distribution Bool :=
  if s == "coin" then .certain false else ⟨[(true,1),(false,1)],by decide⟩

#guard (old.bind bonus).totalVariation (next.bind bonus) == 1/10

-- The original table never visits the changed branch.
private def raised (s : String) := if s == "map" then Distribution.certain true else bonus s

#guard old.expectation (fun a => (bonus a).totalVariation (raised a)) == 0
#guard (old.bind bonus).totalVariation (next.bind raised) == 1/10

private def tables : List (Distribution Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).filterMap fun c =>
      if h : 0 < a+b+c then some ⟨[(0,a),(1,b),(2,c)],by simp; omega⟩ else none

private def events : List (Nat → Bool) :=
  (List.range 8).map fun mask => fun k => mask.testBit k

-- Enumerate all eight events independently of the search for increased outcomes.
private def check (a b : Distribution Nat) : Bool :=
  let changes := events.map fun e => b.probability e - a.probability e
  let gap := a.totalVariation b
  let shared := [0,1,2].any fun k =>
    a.matchingTickets (· == k) > 0 && b.matchingTickets (· == k) > 0
  (gap == 1) == (!shared) &&
  changes.max? == some gap && changes.min? == some (-gap) &&
    (a.increases b).all (fun k => a.probability (· == k) < b.probability (· == k)) &&
    (gap == 0) == (events.all fun e => a.probability e == b.probability e)

#guard tables.length == 26
#guard tables.all fun a => tables.all (check a)

-- Rescaling preserves probabilities but breaks the first recorded draw.
#guard old.firstReplayFailure rescaled == some 0

private def bonusMap : Distribution String :=
  ⟨old.entries ++ [("map",2)],by decide⟩

#guard old.firstReplayFailure bonusMap == none
#guard old.firstTicketChange bonusMap == some 10
#guard old.totalVariation bonusMap == 1/6

example : old.totalVariation bonusMap ≤ 1/6 := by
  exact Rat.le_trans (old.totalVariation_le_of_replay bonusMap (by decide +kernel))
    (by decide +kernel)

end GamelibTest.Variation
