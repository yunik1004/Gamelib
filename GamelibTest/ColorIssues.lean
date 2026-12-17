import Gamelib.Presentation.Representation.ColorIssues

namespace GamelibTest.ColorIssues
open Gamelib

private abbrev Rule := VisualRule Nat Nat Nat RGB
private def red : RGB := ⟨255,0,0⟩
private def blue : RGB := ⟨0,0,255⟩
private def black : RGB := ⟨0,0,0⟩
private def badge (tint : RGB) : Asset Nat (Visual Nat Nat RGB) := ⟨4,"",⟨1,2,tint⟩⟩

#guard VisualRule.issues [] (badge blue) == []
#guard VisualRule.issues [.id 4,.geometry 1,.material 2,.palette [red,blue],.color blue]
  (badge blue) == []

private def mixed : List Rule :=
  [.id 3,.id 4,.geometry 7,.material 0,.palette [],.color red,.palette [red,red],.color red]
private def failures := VisualRule.issues mixed (badge blue)
#guard failures ==
  [(0,.id 4 3),(2,.geometry 1 7),(3,.material 2 0),(4,.palette blue []),
   (5,.color blue red),(6,.palette blue [red,red]),(7,.color blue red)]
#guard failures.map (·.2.channelEdits?) ==
  [none,none,none,none,some [⟨.red,0,255⟩,⟨.blue,255,0⟩],
   some [⟨.red,0,255⟩,⟨.blue,255,0⟩],some [⟨.red,0,255⟩,⟨.blue,255,0⟩]]

-- Tied palettes can suggest different repairs even when both admit a common swatch.
private def tied : List Rule := [.palette [blue,red],.palette [red,blue],.color red]
#guard (VisualRule.issues tied (badge black)).map (·.2.channelEdits?) ==
  [some [⟨.blue,0,255⟩],some [⟨.red,0,255⟩],some [⟨.red,0,255⟩]]
#guard VisualRule.repairColor? tied (badge black) == some red
#guard VisualRule.issues tied (badge red) == []

private def bytes : List UInt8 := [0,128,255]
private def colors : List RGB :=
  bytes.flatMap fun r => bytes.flatMap fun g => bytes.map fun b => ⟨r,g,b⟩

-- Check all 729 transitions, including unchanged bytes and both directions at the extremes.
#guard colors.all fun a => colors.all fun b =>
  let changes : List RGB.ChannelEdit :=
    (if a.red == b.red then [] else [⟨.red,a.red,b.red⟩]) ++
    (if a.green == b.green then [] else [⟨.green,a.green,b.green⟩]) ++
    (if a.blue == b.blue then [] else [⟨.blue,a.blue,b.blue⟩])
  a.editsTo b == changes &&
    (VisualRule.issues [.color b] (badge a)).map (·.2.channelEdits?) ==
      (if a == b then [] else [some changes])

end GamelibTest.ColorIssues
