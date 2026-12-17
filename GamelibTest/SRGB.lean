import Gamelib.Interaction.SRGB

namespace GamelibTest.SRGB
open Gamelib

private def gray (v : UInt8) : RGB := ⟨v,v,v⟩

-- Equality with the requested margin needs one more bisection.
#guard SRGB.uncertaintyBound (9/2) 10 == 55/512
#guard SRGB.iterationsFor (9/2) (55/512) == some 11
#guard SRGB.iterationsFor (9/2) (55/512 + 1/1024) == some 10
#guard SRGB.iterationsFor (9/2) (1/1000) == some 17
#guard SRGB.iterationsFor 1 41 == some 0
#guard SRGB.iterationsFor 1 40 == some 1
#guard SRGB.iterationsFor (1/2) 1 == none
#guard SRGB.iterationsFor 1 0 == none
#guard SRGB.iterationsFor 1 (-1) == none
#guard SRGB.iterationsFor 1 (40/2^100) == some 101

-- A narrow margin does not turn an uncertain verdict into a pass.
#guard SRGB.inkContrast ⟨47,118,233⟩ (gray 0) (9/10) (9/2) 17 == .uncertain
#guard SRGB.inkContrast ⟨47,118,233⟩ (gray 0) (9/10) (9/2) 24 == .fail

-- Both endpoint checks pass, but the background crosses the ink luminance.
#guard SRGB.contrast (gray 118) (gray 0) 4 == .pass
#guard SRGB.contrast (gray 118) (gray 255) 4 == .pass
#guard SRGB.rampContrast (gray 118) (gray 0) (gray 255) 4 == .fail
#guard SRGB.rampContrast (gray 118) (gray 255) (gray 0) 4 == .fail
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 118) (9/2) == .pass
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 119) (9/2) == .fail
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 118) (9/2) 2 == .uncertain
#guard SRGB.rampContrast (gray 0) (gray 118) (gray 255) 1 0 == .pass
#guard SRGB.rampContrast (gray 0) (gray 118) (gray 255) (1/2) == .invalid

-- The short first pass cannot decide these borderline pairs.
#guard SRGB.contrast (gray 118) (gray 255) (9/2) 6 == .uncertain
#guard SRGB.contrast (gray 118) (gray 255) (9/2) 12 == .pass
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 11 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 12 == .pass
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 119) (9/2) 6 == .uncertain
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 119) (9/2) 12 == .fail

-- These colors decode exactly even at zero bisections.
private def exactColors := [gray 0,gray 10,⟨255,0,0⟩,⟨0,255,0⟩,gray 255]
-- Compare both ink orientations with direct linear-light blending.
#guard exactColors.all fun ink => exactColors.all fun scene =>
  [0,1/6,1/2,4/5,1].all fun opacity =>
    [1,101/100,2,9/2,21,22].all fun minimum =>
      let x := (SRGB.luminance ink 0).low
      let y := (SRGB.luminance scene 0).low
      let ratio := Contrast.ratio (Contrast.blend x opacity y) y
      SRGB.inkContrast ink scene opacity minimum 0 ==
        (if minimum ≤ ratio then .pass else .fail)

#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) 11 == .pass
#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) (11001/1000) == .fail
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) (21/11) == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) 2 == .fail
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 2 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 == .pass
#guard SRGB.inkContrast (gray 127) (gray 64) 0 (101/100) 0 == .fail
#guard SRGB.inkContrast (gray 127) (gray 64) 0 1 0 == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (-1/2) 1 == .invalid
#guard SRGB.inkContrast (gray 0) (gray 255) (3/2) 1 == .invalid
#guard SRGB.inkContrast (gray 0) (gray 255) 1 (1/2) == .invalid

private def checkRange (ink a b : RGB) (r : Rat) : Bool :=
  let y := fun color => (SRGB.luminance color 0).low
  let scene : Gamelib.Contrast := ⟨y ink,min (y a) (y b),max (y a) (y b),r⟩
  SRGB.rampContrast ink a b r 0 == (if scene.passes then .pass else .fail)

#guard exactColors.all fun ink => exactColors.all fun a => exactColors.all fun b =>
  [1,101/100,3,9/2,21,22].all fun r => checkRange ink a b r

#guard SRGB.contrast (gray 255) (gray 0) 21 == .pass
#guard SRGB.contrast (gray 255) (gray 0) (21001/1000) == .fail
#guard SRGB.contrast (gray 0) (gray 0) 1 == .pass
#guard SRGB.contrast (gray 255) (gray 255) 0 == .invalid
#guard SRGB.contrast (gray 255) (gray 118) (9/2) 2 == .uncertain
#guard SRGB.contrast (gray 255) (gray 118) (9/2) == .pass
#guard SRGB.contrast (gray 119) (gray 255) (9/2) == .fail
#guard SRGB.contrast ⟨255,0,0⟩ (gray 255) 4 == .fail
#guard SRGB.contrast ⟨0,255,0⟩ (gray 0) 15 == .pass
#guard SRGB.contrast ⟨0,0,255⟩ (gray 0) 3 == .fail

end GamelibTest.SRGB
