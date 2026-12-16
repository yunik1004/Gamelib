import Gamelib.Verification.Inquiry

namespace GamelibTest.Inquiry
open Gamelib.Inquiry

private def guests := [0,1,2,3]
private def questions := [0,1,2,3]
private def reply (q s : Nat) : Bool :=
  match q with
  | 0 => true
  | 1 => s < 2
  | 2 => s == 1
  | _ => s == 3

private def plan := minimum? reply id questions guests
#guard plan.map Prod.fst == some 2
#guard match plan with
  | some (2,.ask 1 branches) =>
    match branches.lookup true, branches.lookup false with
    | some (.ask 2 _), some (.ask 3 _) => true
    | _, _ => false
  | _ => false
#guard guests.all fun s => (plan.bind fun (n,tree) => run reply questions s n tree) == some s
#guard (solve reply id questions 1 guests).isNone
#guard (minimum? reply id [0,1,2] guests).isNone
#guard (minimum? reply id [] []).isNone
#guard (minimum? reply id [] [2,2]).map Prod.fst == some 0
#guard (minimum? reply (· % 2) [] [0,2]).map Prod.fst == some 0
#guard (minimum? reply id [1,1,2,3] [0,1,1,2,3]).map Prod.fst == some 2
#guard (minimum? (fun (_ : Unit) s => s) id [()] guests).map Prod.fst == some 1
#guard run reply [1] 0 1 (.ask 2 [(false,.guess 0)]) == none
#guard run reply [1] 0 1 (.ask 1 [(false,.guess 0)]) == none
#guard run reply [1] 0 0 (.ask 1 [(true,.guess 0)]) == none

-- Four distinct answers require a balanced first split to fit in two binary questions.
-- Three distinct question columns suffice whenever the four reply vectors are distinct.
private def compare (a b c : Nat) :=
  let qs := [a,b,c]
  let signatures := guests.map fun s => qs.map (fun q => q.testBit s)
  let expected := if signatures.eraseDups.length < 4 then none
    else if qs.any (fun q => guests.countP q.testBit == 2) then some 2 else some 3
  let conflict := ambiguity? Nat.testBit id qs guests
  let valid := match conflict with
    | none => expected.isSome
    | some (x,y) => expected.isNone && guests.contains x && guests.contains y && x != y &&
        qs.all (fun q => q.testBit x == q.testBit y)
  valid && (minimum? Nat.testBit id qs guests).map Prod.fst == expected

#guard (List.range 16).all fun a => (List.range 16).all fun b => (List.range 16).all (compare a b)

private def hint (q s : Nat) :=
  if q == 0 then s else if q == 1 then s / 2 else s % 2
private def menu := [0,1,2]
private def charge (q : Nat) := if q == 0 then 7 else 2
private def cheap := minimumCost? hint id menu charge guests
#guard (minimum? hint id menu guests).map Prod.fst == some 1
#guard cheap.map Prod.fst == some 4
#guard guests.all fun s =>
  (cheap.bind fun (price,tree) => runWith hint menu charge s 2 price tree) == some s
#guard (solveWith hint id menu charge 1 4 guests).isNone
#guard (solveWith hint id menu charge 1 7 guests).isSome
#guard (solveWith hint id menu charge 2 3 guests).isNone
#guard (minimumCost? hint id [1] charge guests).isNone
#guard (minimumCost? hint id menu charge []).isNone
#guard (minimumCost? hint id [] charge [2,2]).map Prod.fst == some 0
#guard (minimumCost? hint id menu (fun _ => 0) guests).map Prod.fst == some 0
#guard (minimumCost? hint id menu (fun _ => 10^12) guests).map Prod.fst == some (10^12)
#guard runWith hint menu charge 0 1 6 (.ask 0 [(0,.guess 0)]) == none
#guard runWith hint menu charge 0 1 7 (.ask 0 [(0,.guess 0)]) == some 0
#guard runWith hint menu (fun _ => 0) 0 0 0 (.ask 0 [(0,.guess 0)]) == none

-- The player can buy the answer or learn both independent bits.
private def compareCosts (direct high low : Nat) :=
  let price := fun q : Nat => if q == 0 then direct else if q == 1 then high else low
  (minimumCost? hint id menu price guests).map Prod.fst == some (min direct (high+low))

#guard (List.range 8).all fun a => (List.range 8).all fun b => (List.range 8).all (compareCosts a b)

-- After the first answer the two branches have different costs.
#guard (minimumCost? reply id questions (fun q => q) guests).map Prod.fst == some 4

#guard ambiguity? reply id [1,2] guests == some (2,3)
#guard ambiguity? reply id questions guests == none
#guard ambiguity? reply id [] [1,1,2] == some (1,2)
#guard ambiguity? reply id [] [] == none
#guard ambiguity? reply (· % 2) [] [0,2] == none
#guard ambiguity? hint id [0,1] guests == none
#guard ambiguity? hint id [1] guests == some (0,1)

-- Every question singles out one guest. The last two guests remain indistinguishable.
private def single (q x : Nat) := x == q
#guard ambiguity? single id (List.range 30) (List.range 32) == some (30,31)
#guard (minimum? single id (List.range 30) (List.range 32)).isNone
-- The only question separating the last two guests exceeds the budget.
#guard (solveWith single id (List.range 31) (fun q => if q == 30 then 100 else 1)
  31 99 (List.range 32)).isNone

-- No ambiguous pair, but the all-negative path requires 31 questions.
private def roster := List.range 32
private def names := List.range 31
#guard ambiguity? single id names roster == none
#guard depthBound single id names roster == 31
#guard (solve single id names 30 roster).isNone
#guard (minimum? single id names roster).map Prod.fst == some 31
#guard budgetBound single id names (fun _ => 2) roster 61 == (31,62)
#guard (solveWith single id names (fun _ => 2) 31 61 roster).isNone
#guard (minimumCost? single id names (fun _ => 2) roster).map Prod.fst == some 62
#guard budgetBound single id names (fun _ => 0) roster 0 == (31,0)
#guard depthBound single (fun _ => true) names roster == 0
#guard depthBound single (fun x => x / 2) names roster == 30
#guard depthBound single id [] [0,1] == 0
#guard depthBound single id names [] == 0
#guard budgetBound hint id menu charge guests 4 == (2,4)
#guard budgetBound hint id menu charge guests 7 == (1,2)
end GamelibTest.Inquiry
