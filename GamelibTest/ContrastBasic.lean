import Gamelib.Interaction.Contrast.Basic

namespace GamelibTest.ContrastBasic
open Gamelib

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

-- Check every interval on a nine-point grid by integer cross multiplication.
private def compareGrid (ink lo hi : Nat) : Bool :=
  [(2,2),(6,2),(9,2),(14,2)].all fun (n,d) =>
    let c := Gamelib.Contrast.mk (ink/8 : Rat) (lo/8 : Rat) (hi/8 : Rat) ((n : Rat)/d)
    c.passes == (lo ≤ hi && (List.range 9).all fun b =>
      b < lo || hi < b || n * (20 * min ink b + 8) ≤ d * (20 * max ink b + 8))

#guard (List.range 9).all fun i => (List.range 9).all fun lo => (List.range 9).all (compareGrid i lo)

end GamelibTest.ContrastBasic
