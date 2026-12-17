import Gamelib.Verification.Cover

namespace GamelibTest.Cover
open Gamelib Motion

private def board : List Point := [(0,0),(1,0),(0,1),(1,1)]
private def choices := Gamelib.Cover.placements board board [.identity,.left,.half,.right]
  [(0,0),(1,0)]
#guard choices.length == 4
#guard (Gamelib.Cover.solve (fun _ => choices) board [0,1]).length == 4
#guard (Gamelib.Cover.solve (fun _ => choices) board [0]).isEmpty
#guard (Gamelib.Cover.solve (fun _ : Nat => [[0],[0]]) [0] [0]) == [[[0]]]
#guard (Gamelib.Cover.solve (fun _ : Nat => [[]]) ([] : List Nat) [0]).isEmpty
#guard (Gamelib.Cover.solve (fun _ : Nat => []) ([] : List Nat) []) == [[]]
#guard !Gamelib.Cover.exactFit [0,1,2] [[0,1],[1,2]]
#guard !Gamelib.Cover.exactFit [0,1,2] [[0],[2]]
#guard !Gamelib.Cover.exactFit [0,0] [[0],[0]]
#guard !Gamelib.Cover.exactFit [0] [[0,1]]
#guard Gamelib.Cover.exactFit [0,1,2] [[2],[1,0]]
#guard (Gamelib.Cover.placements board board [.identity] [(0,0),(0,0)]).isEmpty

private def bag : List Point := [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)]
private def space (turns : List Rotation) :=
  Gamelib.Cover.placements bag bag turns [(0,0),(1,0)]
#guard (Gamelib.Cover.pack? (fun _ => space [.identity]) bag [0,1,2]).isNone
#guard (Gamelib.Cover.pack? (fun _ => space [.identity,.left]) bag [0,1,2]).isSome
#guard (Gamelib.Cover.pack? (fun _ => space [.identity]) bag [0,1]).isSome

private def options (i : Nat) :=
  if i == 0 then [[],[1,1],[0,1],[1,2]] else [[0]]
#guard Gamelib.Cover.pack? options [0,1,2,3] [0,1] == some ⟨[[1,2],[0]],[3]⟩
#guard (Gamelib.Cover.pack? options [0,1,2,3] [0,1] (· != 3)).isNone
#guard (Gamelib.Cover.pack? options [0,1,2,3] [0] (· != 2)) == some ⟨[[1,2]],[0,3]⟩
#guard (Gamelib.Cover.pack? options [0,0] []).isNone
#guard (Gamelib.Cover.pack? options [1] [0]).isNone
#guard (Gamelib.Cover.pack? (fun _ : Nat => [[0,9]]) [0,1] [0]).isNone
#guard (Gamelib.Cover.pack? options [0] [] (fun _ => false)).isNone
#guard Gamelib.Cover.pack? options [] [] == some ⟨[],[]⟩
#guard (Gamelib.Cover.pack? (fun _ : Nat => [[0],[1]]) [0,1] [0,0]).isSome

-- A proposed layout keeps its item order. Validation computes free cells in board order.
private def proposed (ps : List (List Nat)) (spare : Nat → Bool) :=
  Gamelib.Cover.validate? options [3,1,2,0,4] [0,1] ps spare
#guard proposed [[1,2],[0]] (fun _ => true) == some ⟨[[1,2],[0]],[3,4]⟩
#guard proposed [[1,2],[0]] (· != 3) == none
#guard proposed [[0],[1,2]] (fun _ => true) == none
#guard proposed [[2,1],[0]] (fun _ => true) == none
#guard proposed [[1,2]] (fun _ => true) == none
#guard proposed [[1,2],[0],[4]] (fun _ => true) == none
#guard Gamelib.Cover.validate? options [0,0] [] [] == none
#guard Gamelib.Cover.validate? options [] [] [] == some ⟨[],[]⟩
#guard Gamelib.Cover.validate? options [0] [0] [[]] == none
#guard Gamelib.Cover.validate? options [0,1] [0] [[1,2]] == none
#guard Gamelib.Cover.validate? options [0,1,2] [0,1] [[0,1],[0]] == none
#guard Gamelib.Cover.validate? options [0,1,2] [0] [[1,1]] == none
#guard decide (Gamelib.Cover.Fits options (fun _ => true) [3,1,2,0,4] [0,1] ⟨[[1,2],[0]],[4,3]⟩)
#guard !decide (Gamelib.Cover.Fits options (fun _ => true) [3,1,2,0,4] [0,1] ⟨[[1,2],[0]],[3,3]⟩)

-- Compare fixed proposals with an independent cell-by-cell count.
private def checkProposal (mask : Nat) (a b : List Nat) : Bool :=
  let cells := [2,0,1]
  let unused := cells.filter fun c => (a ++ b).count c == 0
  let shapes := fun i : Nat => if i == 0 then [[],[1],[0,1],[1,2],[1,1],[3]] else [[0],[2]]
  let ok := (a == [1] || a == [0,1] || a == [1,2]) && (b == [0] || b == [2]) &&
    cells.all (fun c => (a ++ b).count c ≤ 1) && unused.all (fun c => !mask.testBit c)
  let expected := if ok then some (Gamelib.Cover.Packing.mk [a,b] unused) else none
  Gamelib.Cover.validate? shapes cells [0,1] [a,b] (fun c => !mask.testBit c) == expected

#guard (List.range 8).all fun mask =>
  let rows := [[],[0],[1],[2],[3],[1,1],[0,1],[1,2],[2,1]]
  rows.all fun a => rows.all (checkProposal mask a)

-- Compare against all pairs of raw footprints, including invalid candidates.
private def compare (m n required : Nat) :=
  let pick := fun mask : Nat =>
    ([[],[0],[1],[2],[1,2],[0,0]].zipIdx.filter fun e => mask.testBit e.2).map Prod.fst
  let cells := [0,1,2]
  let spare := fun c => !required.testBit c
  let feasible := fun req : List Nat => (pick m).any fun a => (pick n).any fun b =>
    !a.isEmpty && !b.isEmpty && (a ++ b).Nodup &&
      req.all (a ++ b).contains
  let req := cells.filter required.testBit
  let expected := feasible req
  let choices := fun i : Bool => if i then pick m else pick n
  let packed := Gamelib.Cover.pack? choices cells [true,false] spare
  let diagnosis := Gamelib.Cover.coverageConflict? choices cells [true,false] spare
  let valid := match diagnosis with
    | none => expected
    | some core => !expected && !feasible core && core.all req.contains &&
        core.all fun c => feasible (core.erase c)
  let checked := packed.all fun r =>
    Gamelib.Cover.validate? choices cells [true,false] r.footprints spare == some r
  checked && valid && packed.isSome == expected &&
    (!expected || ((Gamelib.Cover.capacityIssue choices cells [true,false] spare).isNone &&
      (Gamelib.Cover.reachableIssue choices cells [true,false] spare).isNone &&
      (Gamelib.Cover.overload? choices cells [true,false]).isNone))

#guard (List.range 64).all fun m => (List.range 64).all fun n =>
  (List.range 8).all (compare m n)

-- Enumerating all solutions would produce 30! permutations.
#guard (Gamelib.Cover.pack? (fun _ : Nat => (List.range 30).map fun c => [c])
  (List.range 30) (List.range 30)).isSome

private def singles (_ : Nat) := (List.range 30).map fun c => [c]
#guard Gamelib.Cover.capacityIssue singles (List.range 30) (List.range 31) ==
  some (.tooSmall 31 30)
#guard (Gamelib.Cover.pack? singles (List.range 30) (List.range 31)).isNone
#guard (Gamelib.Cover.solve singles (List.range 30) (List.range 29)).isEmpty
#guard Gamelib.Cover.capacityIssue singles (List.range 30) (List.range 29) (fun _ => false) ==
  some (.uncovered 29 30)
#guard Gamelib.Cover.capacityIssue options [0] [0,1] == some (.stranded 0)
#guard Gamelib.Cover.capacityIssue options [0,1,2,3] [0,1] (· != 3) == some (.uncovered 0 1)
#guard Gamelib.Cover.capacityIssue (fun _ : Nat => [[0],[0,1,2]]) [0,1,2] [0] (fun _ => false) ==
  none
-- Two items compete for the same slot even though the counts fit.
#guard Gamelib.Cover.capacityIssue (fun _ : Nat => [[0]]) [0,1] [1,2] == none
#guard (Gamelib.Cover.pack? (fun _ : Nat => [[0]]) [0,1] [1,2]).isNone

section
open Gamelib.Cover
-- The last cell is unreachable. A full-board count would leave 30! orders to try.
#guard capacityIssue singles (List.range 31) (List.range 31) == none
#guard reachableIssue singles (List.range 31) (List.range 31) == some (.tooSmall 31 30)
#guard (pack? singles (List.range 31) (List.range 31)).isNone
#guard (solve singles (List.range 31) (List.range 31)).isEmpty

-- Two cells available only to the last item hide the shortage in the first 30.
private def mixed (special : Bool) :=
  if special then [[30],[31]] else singles 0
private def inventory := List.replicate 31 false ++ [true]
#guard reachableIssue mixed (List.range 32) inventory == none
#guard overload? mixed (List.range 32) inventory == some (List.range 30,31)
#guard (pack? mixed (List.range 32) inventory).isNone
#guard (solve mixed (List.range 32) inventory).isEmpty

-- A piece that extends outside the region still needs one cell inside it.
private def bridge (wide : Bool) :=
  if wide then [[0,2],[1,3],[2,9],[3,3]] else [[0],[1]]
#guard overload? bridge [1,0,2,3] [true,false,false] == some ([1,0],3)
#guard overload? bridge [1,0,2,3] [true,false] == none
#guard (pack? bridge [1,0,2,3] [true,false]).isSome

-- Neither region alone is overloaded. Their union has room for three dominoes.
private def dominoes : Nat → List (List Nat)
  | 0 => [[0,1],[2,3]]
  | 1 => [[2,3],[4,5]]
  | _ => [[6],[7],[8]]
#guard reachableIssue dominoes (List.range 9) [0,0,1,1,2] == none
#guard overload? dominoes (List.range 9) [0,0,1,1,2] == some (List.range 6,8)
#guard overload? dominoes [8,5,7,4,3,6,2,1,0] [2,0,1,0,1] == some ([5,4,3,2,1,0],8)
#guard overload? dominoes (List.range 9) [0,0,1,2] == none
#guard (pack? dominoes (List.range 9) [0,0,1,2]).isSome

-- Enumerate every triple of subsets of three disjoint two-cell placements.
private def compareDominoes (a b c : Nat) :=
  let choices := fun m : Nat =>
    ((List.range 3).filter m.testBit).map fun p => [2*p,2*p+1]
  let board := List.range 7
  let feasible := (choices a).any fun x => (choices b).any fun y =>
    (choices c).any fun z => decide (x ++ y ++ z).Nodup
  let conflict := overload? choices board [a,b,c]
  (pack? choices board [a,b,c]).isSome == feasible &&
    (if feasible then conflict.isNone else a*b*c == 0 || conflict.isSome)

#guard (List.range 8).all fun a => (List.range 8).all fun b =>
  (List.range 8).all (compareDominoes a b)

private def shared (i : Nat) :=
  if i == 2 then [[30],[31]] else ((List.range 30).erase i).map fun c => [c]
private def alternating := ((List.range 31).map (· % 2)) ++ [2]
#guard reachableIssue shared (List.range 32) alternating == none
#guard overload? shared (List.range 32) alternating == some (List.range 30,31)
#guard (pack? shared (List.range 32) alternating).isNone
#guard (solve shared (List.range 32) alternating).isEmpty

private def slots (i : Nat) : List (List Nat) :=
  if i == 0 then [[3]] else [[0],[1],[2,2],[2,9],[]]

#guard capacityIssue slots [0,1,2] [1,1] (· == 1) == none
#guard reachableIssue slots [0,1,2] [1,1] (· == 1) == some (.uncovered 1 2)
#guard reachableIssue slots [0,1,2] [1,1] (· == 2) == none
#guard reachableIssue slots [0,1,2] [1,1,1] == some (.tooSmall 3 2)
#guard conflict? slots [0,1,2,3] [1,0,1,1] == some [1,1,1]
#guard candidateCells slots [1,0,2,3] [1,1,1] == [1,0]
#guard conflict? slots [0,1,3] [1,0,1] == none
#guard conflict? slots [0,0] [1] == some []
#guard conflict? slots [] [] == none
#guard conflict? slots [] [0] == some [0]

-- Each row intersects both columns, despite four available cells.
private def strips (row : Bool) : List (List Nat) :=
  if row then [[0,1],[2,3]] else [[0,2],[1,3]]
#guard conflict? strips [0,1,2,3] [true,false] == some [true,false]
#guard conflict? strips [0,1,2,3] [true,true] == none

-- Each end of the strip can be covered, but no placement covers both.
#guard coverageConflict? options [0,1,2] [0] (fun _ => false) == some [0,2]
#guard coverageConflict? options [2,1,0] [0] (· == 1) == some [2,0]
#guard coverageConflict? options [0,1,2] [0] (· == 0) == none
#guard coverageConflict? options [0,1,2] [0] (· == 2) == none
#guard coverageConflict? options [0,1,2,3] [0,1] (· != 3) == some [3]
#guard coverageConflict? options [0,1,2] [0,1] (fun _ => false) == none
#guard coverageConflict? strips [0,1,2,3] [true,false] (· == 3) == some []
#guard coverageConflict? slots [0,0] [] (fun _ => false) == some []
#guard coverageConflict? slots [] [] (fun _ => false) == none
#guard coverageConflict? slots [0] [] (fun _ => false) == some [0]
end

end GamelibTest.Cover
