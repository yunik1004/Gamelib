import Gamelib.Presentation.RGB

namespace GamelibTest.RGB
open Gamelib

private def linearByte (v : UInt8) : Rat := (v.toNat : Rat) / 255
#guard (RGB.mk 255 255 255).relativeLuminance linearByte == some 1
#guard (RGB.mk 0 255 0).relativeLuminance linearByte == some (7152/10000)
#guard (RGB.mk 255 0 0).relativeLuminance (fun v => if v == 255 then 2 else 0) == none
#guard (RGB.mk 0 1 2).relativeLuminance (fun v => if v == 2 then -1 else 0) == none
#guard (RGB.mk 0 1 2).relativeLuminance (fun v => if v == 1 then 3/2 else 0) == none
#guard (RGB.mk 0 0 0).relativeLuminance linearByte == some 0
#guard (List.range 256).all fun i =>
  let v := i.toUInt8
  (RGB.mk v v v).relativeLuminance linearByte == some (linearByte v)

private def black : RGB := ⟨0,0,0⟩
private def white : RGB := ⟨255,255,255⟩
private def blue : RGB := ⟨0,100,220⟩
private def dark : RGB := ⟨0,97,216⟩
private def light : RGB := ⟨0,103,224⟩

#guard black.distanceSq white == 195075
#guard white.distanceSq black == 195075
#guard blue.distanceSq dark == 25
#guard blue.nearest? [] == none
#guard blue.nearest? [white,dark,light,light] == some dark
#guard blue.nearest? [light,dark] == some light
#guard blue.nearestWithin? [white,dark,light] 24 == none
#guard blue.nearestWithin? [white,dark,light] 25 == some dark
#guard blue.nearestWithin? [white,dark,blue,light] 0 == some blue
#guard blue.nearestWithin? [white,dark,light] 0 == none
#guard black.nearestWithin? [] 195075 == none
#guard white.nearestWithin? [black] 195075 == some black

-- Compare with a stable sort of the swatches inside the budget.
private def squared (a b : UInt8) :=
  let x := a.toNat
  let y := b.toNat
  (max x y - min x y) ^ 2

private def reference (a : RGB) (swatches : List RGB) (limit : Nat) :=
  let cost := fun b : RGB =>
    squared a.red b.red + squared a.green b.green + squared a.blue b.blue
  ((swatches.filter (fun b => cost b ≤ limit)).mergeSort
    (fun b c => cost b ≤ cost c)).head?

private def samples := [black,white,blue,dark,light,⟨255,100,220⟩]

#guard samples.all fun a => samples.all fun b => samples.all fun c =>
  [0,24,25,65025,195075].all fun limit =>
    a.nearestWithin? [b,c] limit == reference a [b,c] limit

end GamelibTest.RGB
