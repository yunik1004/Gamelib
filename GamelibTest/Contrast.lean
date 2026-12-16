import Gamelib.Interaction.Contrast
import Gamelib.Interaction.SRGB
import Gamelib.Verification.Search

namespace GamelibTest.Contrast
open Gamelib
private def linearByte (v : UInt8) : Rat := (v.toNat : Rat) / 255
#guard (RGB.mk 255 255 255).relativeLuminance linearByte == some 1
#guard (RGB.mk 0 255 0).relativeLuminance linearByte == some (7152/10000)
#guard (RGB.mk 255 0 0).relativeLuminance (fun v => if v == 255 then 2 else 0) == none


#guard Contrast.ratio 0 1 == 21
#guard Contrast.ratio 1 0 == 21
#guard (Contrast.mk 0 (7/40) 1 (9/2)).passes
#guard !(Contrast.mk 0 (17499/100000) 1 (9/2)).passes
#guard !(Contrast.mk 0 1 0 1).passes
#guard !(Contrast.mk 0 0 1 (1/2)).passes
#guard !(Contrast.mk (-1) 0 1 1).passes
#guard !(Contrast.mk 1 0 2 1).passes

-- Endpoints alone miss the failure at an intermediate scene luminance.
private def middle : Gamelib.Contrast := ⟨1/5,0,1,4⟩
#guard Contrast.ratio middle.ink 0 ≥ 4
#guard Contrast.ratio middle.ink 1 ≥ 4
#guard !middle.passes && middle.worst == 1/5

private def caption : Gamelib.Contrast := ⟨1,0,1,9/2⟩
#guard caption.firstOpacity 0 [0,4/5,49/60,1] == some (49/60)
#guard caption.firstOpacity 0 [1,49/60] == some 1
#guard caption.firstOpacity 1 [0,1/2,1] == none
#guard caption.firstOpacity 0 [-1,2,1] == some 1
#guard caption.overlay 0 0 == some caption
#guard caption.overlay 0 1 == some ⟨1,0,0,9/2⟩
#guard (caption.overlay 2 1).isNone
#guard ((Contrast.mk 1 1 0 2).overlay 0 1).isNone

private def lightInk : Gamelib.Contrast := ⟨1,0,1/10,9/2⟩
private def darkInk : Gamelib.Contrast := ⟨0,1,1,9/2⟩
#guard lightInk.minimumInkOpacity == some (7/12)
#guard darkInk.minimumInkOpacity == some (49/60)
#guard lightInk.fadePasses 1 (7/12)
#guard lightInk.fadePasses (7/12) 1
#guard !lightInk.fadePasses (7/12 - 1/100000) 1
#guard !lightInk.fadePasses 1 2
#guard !lightInk.fadePasses (-1) 1
#guard darkInk.inkPasses (49/60)
#guard !darkInk.inkPasses (49/60 - 1/100000)
#guard middle.minimumInkOpacity == none
#guard ({middle with minimum := 1}).minimumInkOpacity == some 0
#guard ({darkInk with minimum := 21}).minimumInkOpacity == some 1
#guard ({darkInk with minimum := 22}).minimumInkOpacity == none
#guard ({darkInk with high := 0}).minimumInkOpacity == none
#guard ({darkInk with minimum := 0}).minimumInkOpacity == none

-- Composite in sixteenths, then compare ratios by integer cross products.
#guard Id.run do
  for ink in [:5] do
    for lo in [:5] do
      for hi in [:5] do
        for n in [2,3,9,14] do
          let c := Gamelib.Contrast.mk (ink/4 : Rat) (lo/4 : Rat) (hi/4 : Rat) (n/2 : Rat)
          let least := c.minimumInkOpacity
          for alpha in [:5] do
            let expected := lo ≤ hi && (List.range 5).all fun b =>
              let fg := alpha * ink + (4-alpha) * b
              let bg := 4 * b
              b < lo || hi < b || n * (20 * min fg bg + 16) ≤ 2 * (20 * max fg bg + 16)
            let a := (alpha/4 : Rat)
            if c.inkPasses a != expected || least.any (· ≤ a) != expected then return false
            if c.fadePasses a 1 != expected then return false
  return true

private def panel : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,100,100⟩
  widgets := [
    {id := 0, frame := ⟨0,0,20,20⟩, handle := fun _ _ => some ()},
    {id := 1, frame := ⟨20,0,20,20⟩, handle := fun _ _ => none, enabled := fun _ => false},
    {id := 2, frame := ⟨40,0,20,20⟩, handle := fun _ _ => none},
    {id := 3, frame := ⟨60,0,20,20⟩, handle := fun _ _ => none, visible := fun _ => false}]

private def style (bright : Bool) (id : Nat) : Option Gamelib.Contrast :=
  if !bright then caption.overlay 0 1 else
  match id with
  | 0 => some middle
  | 1 => some ⟨1,1,0,2⟩
  | _ => none

private def game : Gamelib.System Bool Bool Unit := ⟨false,fun _ a => some ⟨a,[]⟩⟩

#guard (panel.readable style).test false
#guard panel.contrastIssues style true == [.low 0 (1/5) 1 4,.invalid 1,.missing 2]
#guard ((game.violation [false,true] 1 [panel.readable style]).map (·.actions)) == some [true]

-- Check every interval on a nine-point grid by integer cross multiplication.
private def compareGrid (ink lo hi : Nat) : Bool :=
  [(2,2),(6,2),(9,2),(14,2)].all fun (n,d) =>
    let c := Gamelib.Contrast.mk (ink/8 : Rat) (lo/8 : Rat) (hi/8 : Rat) ((n : Rat)/d)
    c.passes == (lo ≤ hi && (List.range 9).all fun b =>
      b < lo || hi < b || n * (20 * min ink b + 8) ≤ d * (20 * max ink b + 8))

#guard (List.range 9).all fun i => (List.range 9).all fun lo => (List.range 9).all (compareGrid i lo)

private def gray (v : UInt8) : RGB := ⟨v,v,v⟩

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

-- These colors decode exactly even at zero bisections.
private def exactColors := [gray 0,gray 10,⟨255,0,0⟩,⟨0,255,0⟩,gray 255]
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

-- Cross-check all byte codes with the integer form of the transfer function.
private def channelCheck (v : Nat) : Bool :=
  let b := SRGB.channel v.toUInt8
  if v ≤ 10 then b.low == b.high && b.low * 255 * 1292 == v * (100 : Rat)
  else
    let num := v * 1000 + 55 * 255
    let den := 1055 * 255
    b.low^5 * (den : Rat)^12 ≤ (num : Rat)^12 &&
      (num : Rat)^12 ≤ b.high^5 * (den : Rat)^12 && (b.high - b.low) * 2^24 ≤ 1

#guard (List.range 256).all channelCheck

end GamelibTest.Contrast
