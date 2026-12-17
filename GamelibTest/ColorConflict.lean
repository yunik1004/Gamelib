import Gamelib.Presentation.Representation.ColorConflict

namespace GamelibTest.ColorConflict
open Gamelib

private abbrev Rule := VisualRule Bool Bool Bool RGB

private def red : RGB := ⟨255,0,0⟩
private def blue : RGB := ⟨0,0,255⟩
private def green : RGB := ⟨0,255,0⟩
private def asset : Asset Bool (Visual Bool Bool RGB) :=
  ⟨true,"badge",⟨false,true,red⟩⟩

private def conflict (rs : List Rule) := VisualRule.colorConflict? rs asset
private def repairs (rs : List Rule) := VisualRule.singleColorRepairs? rs asset

private def a : Rule := .palette [red,blue]
private def b : Rule := .palette [blue,green]
private def c : Rule := .palette [red,green]

#guard conflict [] == none
#guard repairs [] == none
#guard conflict [a,b] == none
#guard repairs [a,b] == none
#guard conflict [a,b,c] == some [0,1,2]
#guard repairs [a,b,c] == some [0,1,2]
#guard conflict [.geometry false,a,a,.id true,b,c] == some [2,4,5]
#guard repairs [.geometry false,a,a,.id true,b,c] == some [4,5]
#guard conflict [a,b,c,.palette []] == some [0,1,2]
#guard repairs [a,b,c,.palette []] == some []
#guard conflict [.material false,a,b] == some [0]
#guard repairs [.material false,a,b] == some [0]
#guard conflict [.color red,.palette []] == some [1]
#guard repairs [.color red,.color blue,.color red] == some [1]

-- All colors mentioned in the rule alphabet occur in the search domain.
private def feasible (rs : List Rule) :=
  [red,green,blue].any fun color => rs.all fun
    | .color x => color == x
    | .palette xs => xs.contains color
    | .id i => i
    | .geometry g => !g
    | .material m => m

private def check (rs : List Rule) :=
  if feasible rs then conflict rs == none && repairs rs == none
  else
    let ids := List.range rs.length
    let deletions := ids.filter fun i => feasible (rs.eraseIdx i)
    repairs rs == some deletions &&
    match conflict rs with
    | none => false
    | some picked =>
      let core := picked.filterMap fun i => rs[i]?
      let last := ids.find? fun i => !feasible (rs.take (i+1))
      picked == ids.filter picked.contains && picked.getLast? == last &&
        !feasible core && (List.range core.length).all fun i => feasible (core.eraseIdx i)

private def alphabet : List Rule :=
  [a,b,c,.color red,.color blue,.id true,.geometry true,.material false,.palette []]

#guard alphabet.all fun w => alphabet.all fun x => alphabet.all fun y =>
  alphabet.all fun z => check [w,x,y,z]

end GamelibTest.ColorConflict
