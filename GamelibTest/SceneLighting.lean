import Gamelib.Presentation.SceneLighting

namespace GamelibTest.SceneLighting
open Gamelib

def lamp : Spotlight :=
  {position := ⟨0,0,0⟩,axis := {axis := ⟨0,0,1⟩},cutoff := 3/5,intensity := 4,radius := 5}
def wall : Box3 := ⟨⟨0,0,3⟩,⟨1,1,3⟩⟩

#guard lamp.sample [] lamp.position == 4
#guard lamp.sample [] ⟨4,0,3⟩ == 2
#guard lamp.sample [] ⟨4,0,2⟩ == 0
#guard lamp.sample [] ⟨0,0,-3⟩ == 0
#guard lamp.sample [wall] ⟨0,0,5⟩ == 0
#guard lamp.shadowed [wall] ⟨0,0,3⟩
#guard !lamp.shadowed [wall] ⟨0,0,2⟩
#guard Spotlight.illumination [lamp,lamp] (1/8) [] ⟨0,0,5⟩ == 33/8
#guard Spotlight.illumination [lamp] (1/8) [wall] ⟨0,0,5⟩ == 1/8

def lens : RenderLens :=
  {focal := 2,aperture := 1,focus := 6,near := 2,far := 12,exposure := 1/2}
#guard lens.project? ⟨1,-2,2⟩ == some (1,-2)
#guard lens.project? ⟨1,-2,12⟩ == some (1/6,-1/3)
#guard lens.project? ⟨0,0,1⟩ == none
#guard lens.project? ⟨0,0,13⟩ == none
#guard lens.blur? 0 == none
#guard lens.blur? 3 == some (1/2)
#guard lens.blur? 6 == some 0
#guard lens.blur? 12 == some (1/4)
#guard {lens with aperture := 0, valid := by decide +kernel}.blur? 3 == some 0
#guard [-2,1,4].map lens.expose == [0,1/2,1]

end GamelibTest.SceneLighting
