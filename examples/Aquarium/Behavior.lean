import Aquarium.Chase
namespace Aquarium.Behavior
open Aquarium.Runtime World Gamelib

/-- Coordinates are tile centres. Equal path lengths use row then column order. -/
def reading (a b : Cell) := a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)

def toward (known : List String) (zone : String) (src dst : Cell) : Option Cell := do
  let net : Network Cell := ⟨fun c => ((grid zone).neighbors c).filter (allowed known zone)⟩
  let dist ← net.distance src dst 288
  if dist == 0 then return src
  ((net.neighbors src).mergeSort reading).find? fun n =>
    net.distance n dst (dist-1) == some (dist-1)

def jelly (known : List String) (zone : String) (pos oldPlayer : Cell)
    (lights : List (String × Nat × Cell)) (chasing flashlight : Bool) : Option Cell := do
  match jellyLight (lights.map fun (id,time,_) => (id,time)) with
  | some id =>
    let (_,_,goal) ← lights.find? (·.1 == id)
    toward known zone pos goal
  | none => if chasing && flashlight && zone == "zone_jelly" then some oldPlayer else none

def eelTarget (candidates : List (Cell × Nat)) :=
  (candidates.mergeSort fun (a,x) (b,y) => x < y || (x == y && reading a b)).head?.map Prod.fst

inductive Mode where
  | dormant | hold | align | dash | patrol | lunge
  deriving DecidableEq

def eel (prior : Mode) (reset noise lit hasTarget aligned arrived : Bool) : Mode :=
  if reset then .dormant
  else if !lit || !hasTarget then
    if prior != .dormant || noise then .hold else .dormant
  else if (prior == .align && aligned) || (prior == .dash && !arrived) then .dash
  else .align

def crabNodes (b : Puzzle.Board) (second : Bool) : List Cell :=
  match b.lookup "label_benthic", second with
  | some "holder_dep_b", false => [(15,5),(15,7),(9,7),(9,5)]
  | some "holder_dep_drain", false => [(15,7),(9,7),(9,5),(15,5)]
  | some "holder_dep_drain", true => [(20,6),(22,6),(22,8),(20,8)]
  | _,_ => []

def crab (prior : Mode) (reset noise active sameRoom arrived : Bool)
    (distanceUnits : Nat) : Mode :=
  if reset then .dormant
  else if prior == .lunge && !arrived then .lunge
  else if !active then if prior != .dormant || noise then .hold else .dormant
  else if prior == .patrol && sameRoom && distanceUnits ≤ 900 then .lunge
  else .patrol

#guard jelly [] "zone_jelly" (2,2) (3,4) [("r",2,(1,3)),("l",2,(3,1))] false false == some (2,1)
#guard jelly [] "zone_jelly" (2,2) (3,4) [] true true == some (3,4)
#guard jelly [] "zone_jelly" (2,2) (3,4) [] false true == none
#guard toward [] "zone_jelly" (13,8) (13,7) == none
#guard toward ["help_jelly"] "zone_jelly" (13,8) (13,7) == some (13,7)
#guard eelTarget [((2,3),10),((4,2),10),((1,1),30)] == some (4,2)
#guard eel .align false false true true true false == .dash
#guard eel .dash false false false true true false == .hold
#guard eel .hold true true true true true false == .dormant
#guard (crabNodes Puzzle.initial true).isEmpty
#guard (crabNodes (Puzzle.run ["holder_dep_b_source","holder_dep_drain"]) true).length == 4
#guard crab .patrol false false true true false 900 == .lunge
#guard crab .patrol false false true true false 901 == .patrol
#guard crab .lunge true false true true false 100 == .dormant
end Aquarium.Behavior
