import Gamelib.Verification.Repair

open Gamelib.Assignment
namespace RepairTest

structure Request where
  row : Nat
  value : Bool
  weight : Nat
  deriving Repr, DecidableEq

def rule (r : Request) := Restriction.pin id r.row r.value

def choose := repair (fun _ _ => true) rule Request.weight [[false,true]]
def a : Request := ⟨0,true,5⟩
def b : Request := ⟨0,false,3⟩
def c : Request := ⟨1,true,0⟩

#guard choose [] [a,b,b] == .assigned [false] [a] 5
#guard choose [a] [a,b,b] == .assigned [true] [b,b] 6
#guard choose [a,b] [] == .impossible
#guard choose [a,b] [c] == .invalidRow c
#guard choose [c] [] == .invalidRow c
#guard choose [] [a,{b with weight := 5}] == .assigned [true] [{b with weight := 5}] 5
#guard choose [] (List.replicate 100 a) == .assigned [true] [] 0
#guard repair (· != ·) rule Request.weight [] [] [] == .assigned [] [] 0
#guard repair (· != ·) rule Request.weight [[]] [] [] == .impossible

-- Only two assignments exist even though 512 preferences conflict.
#guard choose [] (List.replicate 256 b ++ List.replicate 256 a) ==
  .assigned [true] (List.replicate 256 b) 768

-- The cheaper branch is visited second. Verify its entire missed list and
-- the inclusive budget boundary after a long sequence of pending alternatives.
private def many := List.replicate 50000 b ++ List.replicate 50000 a
#guard penalty rule Request.weight many [false] == 250000
#guard choose [] many == .assigned [true] (List.replicate 50000 b) 150000
#guard repairWithin (fun _ _ => true) rule Request.weight [[false,true]] [] many 150000 ==
  some ([true],150000)
#guard repairWithin (fun _ _ => true) rule Request.weight [[false,true]] [] many 149999 == none

-- A preference can accept several candidates. The cheaper branch must preserve
-- the earlier-to-later direction of the compatibility predicate.
def band (p : Nat × Nat) : Restriction Nat :=
  ⟨p.1, fun x => if p.1 == 0 then x ≥ 2 else x ≤ 2⟩
#guard repair (· < ·) band Prod.snd [[1,2,3],[1,2,3,4]] [] [(0,2),(1,3)] ==
  .assigned [1,2] [(0,2)] 2

-- Enumerate complete two-row assignments independently of the repair search.
def check (required prefs : List Request) : Bool :=
  let solutions := [[false,true],[true,false]].filter fun xs =>
    required.all fun r => xs[r.row]? == some r.value
  let failed := fun (xs : List Bool) => prefs.filter fun r => xs[r.row]? != some r.value
  let price := fun xs => ((failed xs).map Request.weight).sum
  let bounded := [0,3,5,20].all fun budget =>
    match repairWithin (· != ·) rule Request.weight (List.replicate 2 [false,true])
        required prefs budget with
    | none => solutions.all fun xs => price xs > budget
    | some (xs,n) => solutions.contains xs && n == price xs && n ≤ budget &&
        solutions.all fun ys => n ≤ price ys
  bounded && match repair (· != ·) rule Request.weight (List.replicate 2 [false,true]) required prefs with
  | .invalidRow _ => false
  | .impossible => solutions.isEmpty
  | .assigned xs misses total =>
    solutions.contains xs && misses == failed xs && total == price xs &&
      solutions.all fun ys => total ≤ price ys

def requests : List Request := [a,b,c,⟨1,false,2⟩]

#guard [[],[a],[b],[a,c],[c]].all fun required =>
  requests.all fun w => requests.all fun x => requests.all fun y => requests.all fun z =>
    check required [w,x,y,z]

-- The cost of a single incompatible preference used to trigger a search through
-- subsets of the repeated preference, even after its value was fixed.
private def pick (rs : List Bool) := [true,false].find? fun x => rs.all (· == x)

private def repeated (n price : Nat) :=
  Gamelib.Preference.minimize pick (fun b => if b then 1 else price)
    [] (List.replicate n true ++ [false])

#guard repeated 20 100 == some (false,20)
#guard repeated 21 100 == some (false,21)
#guard repeated 4 4 == some (true,4)
#guard repeated 3 0 == some (true,0)
#guard Gamelib.Preference.minimize pick (fun _ => 0) [false,true] [] == none
#guard Gamelib.Preference.minimize pick (fun _ => 2) [true] [false,false] == some (true,4)
#guard Gamelib.Preference.minimize pick (fun _ => 2) [true] (List.replicate 100000 false) ==
  some (true,200000)
#guard Gamelib.Preference.penalty (· == ·) (fun _ => 2) (List.range 100000) 1 == 199998
#guard Gamelib.Preference.minimize pick (fun _ => 1) [] (List.replicate 10000 false) ==
  some (false,0)
example : repeated 512 100 = some (true,100) := by native_decide

end RepairTest
