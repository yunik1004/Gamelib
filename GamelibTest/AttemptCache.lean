import Gamelib.Simulation.AttemptMenu.Cache

namespace GamelibTest.AttemptCache
open Gamelib

private abbrev Key := Nat × Nat × Nat

-- Waiting is free. The draw repeats one successor and lists a zero-weight
-- state. Buying a win costs one coin in state 0 and two in state 1.
private def menu : AttemptMenu Nat Bool where
  goal := (· == 2)
  actions s := if s == 9 then [] else [false,true]
  draw s buy :=
    if buy then ⟨s+1,.certain 2⟩
    else ⟨0,⟨[(0,1),(9,0),(1,2),(0,1)],by decide⟩⟩

-- Enumerate distinct successors by hand, without reading the menu tables.
private def successors : Key → List Key
  | (_,_,0) | (2,_,_) | (9,_,_) => []
  | (s,b,n+1) => [(0,b,n),(1,b,n)] ++ if b > s then [(2,b-(s+1),n)] else []

private def check (requests : List Key) : Bool :=
  let keys := Nat.repeat (fun xs : List Key => (xs ++ xs.flatMap successors).eraseDups)
    3 requests.eraseDups
  let (lookup,count) := menu.successRule.prepareMany requests
  let (onDemand,prepared) := menu.successRule.prepareManyOnDemand requests
  let direct := fun (s,b,n) => menu.best s b n
  count == keys.length && prepared == keys.length &&
    ((1,5,2) :: keys).all (fun (s,b,n) =>
      let expected := direct (s,b,n)
      lookup s b n == expected && onDemand s b n == expected) &&
    menu.solveMany requests == (requests.map direct,keys.length)

#guard check []
#guard check [(9,0,3),(9,0,3)]
#guard (menu.successRule.prepareMany [(2,3,3),(2,3,3),(1,2,0)]).2 == 2
#guard (menu.successRule.prepareMany [(0,0,1),(0,0,0),(1,0,0)]).2 == 3
#guard (menu.successRule.prepareMany [(1,1,1)]).2 == 3
#guard (menu.successRule.prepareMany [(1,2,1)]).2 == 4

private def requests : List Key :=
  (List.range 3).flatMap fun s => (List.range 3).flatMap fun b =>
    (List.range 4).map fun n => (s,b,n)

-- Every ordered pair of requests at horizons zero through three.
#guard requests.all fun a => requests.all fun b => check [a,b]

-- The recurrence can ask for a state and balance outside the menu's successors.
private def shifted : AttemptMenu.Recurrence menu Nat where
  direct s b n := s + b + 12*n
  step s b _ next := next (s+10) (b+2)
  step_eq := by intros; dsimp only; omega

#guard
  let (lookup,count) := shifted.prepareOnDemand 0 0 2
  count == 5 && lookup 0 0 2 == 24 && lookup 1 0 1 == 13 &&
    lookup 10 2 1 == 24 && lookup 9 3 4 == 60

#guard
  let (lookup,count) := shifted.prepareManyOnDemand [(0,0,2),(1,0,1),(0,0,2),(2,5,3)]
  count == 6 && lookup 2 5 3 == 43 && lookup 1 3 4 == 52 && lookup 0 0 2 == 24

#guard
  let (lookup,count) := shifted.prepareManyOnDemand []
  count == 0 && lookup 1 3 4 == 52 && lookup 2 5 0 == 7

private def chain (duplicate : Bool) : AttemptMenu Nat Unit where
  goal _ := false
  actions _ := [()]
  draw s _ := ⟨1,if duplicate then ⟨[(s+1,1),(s+1,2)],by simp⟩ else .certain (s+1)⟩

-- A single cached child is valid only for its exact state and balance.
-- Read both neighbours separately so an incorrect reuse returns zero.
private def neighbours (duplicate : Bool) : AttemptMenu.Recurrence (chain duplicate) Nat where
  direct s b n := s + 2*b + 4*n
  step s b n next :=
    if b = 0 then s + 4*(n+1) else
      let child := next (s+1) (b-1)
      if next (s+2) (b-1) = child+1 ∧ next (s+1) b = child+2 then child+5 else 0
  step_eq := by
    intros
    dsimp only
    split
    · omega
    · split <;> omega

-- Starting at (0, depth+2, depth+2) reaches the prepared key after depth draws.
#guard [false,true].all fun duplicate => (List.range 17).all fun depth =>
  let rule := neighbours duplicate
  let (lookup,count) := rule.prepareOnDemand depth 2 2
  let (fresh,empty) := rule.prepareManyOnDemand []
  let n := depth+2
  count == 3 && empty == 0 &&
    [(0,n,n),(1,n,n),(0,n+1,n),(0,n-1,n),(0,n,0),(depth,2,2)].all fun (s,b,t) =>
      let expected := rule.direct s b t
      lookup s b t == expected && fresh s b t == expected

-- Return the key itself so each successor lookup must get all three fields right.
private def probe : AttemptMenu.Recurrence menu Key where
  direct s b n := (s,b,n)
  step s b n next :=
    let queries := [(0,b),(1,b),(2,b-(s+1)),(9,b),(0,b+1)]
    if queries.all (fun (t,c) => next t c == (t,c,n)) then (s,b,n+1) else (0,0,0)
  step_eq := by intros; simp

-- Prepare every subset of the three children, a zero-weight state and a
-- different balance. A deeper key can be shared by both free successors.
private def overlap (b n mask : Nat) : Bool :=
  let keys := [(0,b,n),(1,b,n),(2,b-1,n),(9,b,n),(0,b+1,n)] ++
    (if n == 0 then [] else [(1,b,n-1)])
  let retained := keys.zipIdx.filterMap fun (k,i) => if mask.testBit i then some k else none
  let (lookup,count) := probe.prepareManyOnDemand retained
  let reachable := Nat.repeat (fun xs : List Key => (xs ++ xs.flatMap successors).eraseDups)
    n retained
  count == reachable.length &&
    ((0,b,n+1) :: keys).all fun (s,c,t) => lookup s c t == probe.direct s c t

#guard [1,2,3].all fun b => (List.range 4).all fun n =>
  (List.range (if n == 0 then 32 else 64)).all (overlap b n)

-- All 3,000 continuation calls share two terminal keys. Only the winning
-- key is already prepared when the opening draw is requested.
private def alternating (extra : Nat) : Distribution Bool :=
  let pair := [(true,2),(false,1)]
  ⟨pair ++ (List.replicate extra pair).flatten,by simp [pair]; omega⟩

private def wide : AttemptMenu Bool Unit where
  goal := id
  actions _ := [()]
  draw _ _ := ⟨1,alternating 1499⟩

#guard
  let (lookup,count) := wide.successRule.prepareOnDemand true 0 0
  let expected : PolicyValue Unit := ⟨some (),2/3⟩
  count == 1 && lookup false 1 1 == expected && wide.solveMany [(false,1,1)] == ([expected],3)

end GamelibTest.AttemptCache
