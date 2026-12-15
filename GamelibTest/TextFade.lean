import Gamelib.Interaction.TextFade
import Gamelib.Verification.Search

namespace GamelibTest.TextFade
open Gamelib

private def caption : Gamelib.TextFade :=
  ⟨⟨1,0,1/10,9/2⟩,Window.mk 100 140,Window.mk 107 134,⟨12,12⟩⟩

#guard (caption.readableWindow.map fun w => (w.start,w.stop)) == some (107,134)
#guard caption.firstMiss == none
#guard ({caption with required := Window.mk 106 134}).firstMiss == some 106
#guard ({caption with required := Window.mk 107 135}).firstMiss == some 134
#guard ({caption with required := Window.mk 134 135}).firstMiss == some 134
#guard ({caption with display := Window.mk 100 110}).readableWindow.isNone
#guard ({caption with display := Window.mk 100 (10^12),required := Window.mk 107 (10^12)}).firstMiss ==
  some (10^12 - 6)

private def panel : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,200,60⟩
  widgets := (List.range 6).map fun i =>
    {id := i, frame := ⟨20*i,0,20,20⟩, handle := fun _ _ => none,
     enabled := fun _ => i != 1, visible := fun _ => i != 5}

private def style (changed : Bool) (i : Nat) : Option Gamelib.TextFade :=
  if !changed then some caption else
    match i with
    | 0 => some {caption with required := Window.mk 107 135}
    | 1 => some {caption with required := Window.mk 98 110}
    | 2 => some {caption with contrast := ⟨1,0,1,2⟩}
    | 3 => some {caption with contrast := ⟨1,1,0,2⟩}
    | _ => none

private def game : System Bool Bool Unit := ⟨false,fun _ a => some ⟨a,[]⟩⟩
#guard (panel.readableFades style).test false
#guard panel.fadeIssues style true ==
  [.low 0 134 (1/2) (7/12),.outside 1 98,.unattainable 2 107,.invalid 3,.missing 4]
#guard (game.violation [false,true] 1 [panel.readableFades style]).map (·.actions) == some [true]

-- Compare the closed form with direct tick sampling, including short
-- displays, overlapping ramps and requirements outside the display.
#guard Id.run do
  for rise in [:7] do
    for fall in [:7] do
      for contrast in [caption.contrast,⟨0,1,1,9/2⟩,⟨1,0,1,1⟩,⟨1,0,1,2⟩] do
        for required in [Window.mk 1 4,Window.mk 2 7,Window.mk 4 6,Window.mk 5 9] do
          let f : Gamelib.TextFade := ⟨contrast,Window.mk 2 7,required,⟨rise,fall⟩⟩
          let readable := fun t => f.display.active t && contrast.inkPasses (f.fade.gain f.display t)
          let ticks := List.range 10
          if f.firstMiss != ticks.find? (fun t => required.active t && !readable t) then return false
          if !ticks.all (fun t => f.readableWindow.any (·.active t) == readable t) then return false
  return true

end GamelibTest.TextFade
