import Gamelib.Presentation.Representation.Color

namespace GamelibTest.ColorRepair
open Gamelib

private abbrev Rule := VisualRule Bool Bool Bool RGB

private def black : RGB := ⟨0,0,0⟩
private def red : RGB := ⟨255,0,0⟩
private def blue : RGB := ⟨0,0,255⟩
private def colors := [black,red,blue]
private def sprite (c : RGB) : Asset Bool (Visual Bool Bool RGB) :=
  ⟨true,"badge",⟨false,true,c⟩⟩

#guard (sprite black).recolor blue == sprite blue
#guard VisualRule.repairColor? [] (sprite red) == some red
#guard VisualRule.repairColor? [.palette []] (sprite black) == none
#guard VisualRule.repairColor? [.palette [blue,red],.color blue] (sprite red) == some blue
#guard VisualRule.repairColor? [.color red,.material false] (sprite blue) == none

-- The first palette breaks ties even when a later palette reverses the order.
#guard VisualRule.repairColor?
  [.geometry false,.palette [blue,blue,red],.palette [red,blue]] (sprite black) == some blue
#guard VisualRule.repairColor?
  [.palette [red,blue],.palette [blue,red]] (sprite black) == some red

-- The shorter Euclidean edit changes two channels and has the larger Manhattan distance.
#guard VisualRule.repairColor? [.palette [⟨0,5,0⟩,⟨3,3,0⟩]] (sprite black) == some ⟨3,3,0⟩

private def allowed (c : RGB) : Rule → Bool
  | .id i => i
  | .geometry g => !g
  | .material m => m
  | .color x => x == c
  | .palette xs => xs.contains c

private def distance (a b : RGB) : Nat :=
  let square := fun (x y : UInt8) => (x.toNat - y.toNat + (y.toNat - x.toNat)) ^ 2
  square a.red b.red + square a.green b.green + square a.blue b.blue

-- Search the entire test universe. A winner must beat or tie every feasible alternative.
private def reference (rules : List Rule) (start : RGB) : Option RGB :=
  let feasible := colors.filter fun c => rules.all (allowed c)
  let order := (rules.findSome? fun
    | .palette xs => some xs
    | _ => none).getD colors
  feasible.find? fun c => feasible.all fun d =>
    distance start c < distance start d ||
      (distance start c == distance start d && order.idxOf c ≤ order.idxOf d)

private def alphabet : List Rule :=
  [.id false,.id true,.geometry false,.geometry true,.material false,.material true,.palette []] ++
  colors.flatMap fun c =>
    [.color c,.palette [c]] ++ colors.map fun d => .palette [c,d]

private def compareAll (rules : List Rule) (remaining : Nat) : Bool :=
  (colors.all fun c => VisualRule.repairColor? rules (sprite c) == reference rules c) &&
    match remaining with
    | 0 => true
    | n+1 => alphabet.all fun r => compareAll (r :: rules) n

-- All 33,465 cases with three starting colors, up to three rules and palettes of length 0–2.
#guard alphabet.length == 22
#guard compareAll [] 3

end GamelibTest.ColorRepair
