import Gamelib.Interaction.SRGB.Channel

namespace GamelibTest.SRGBChannel
open Gamelib

-- Check the integer transfer equation and the exact width at each precision.
private def channelCheck (v n : Nat) : Bool :=
  let b := SRGB.channel v.toUInt8 n
  if v ≤ 10 then b.low == b.high && b.low * 255 * 1292 == v * (100 : Rat)
  else if v == 255 then b == ⟨1,1⟩
  else
    let num := v * 1000 + 55 * 255
    let den := 1055 * 255
    b.low^5 * (den : Rat)^12 ≤ (num : Rat)^12 &&
      (num : Rat)^12 < b.high^5 * (den : Rat)^12 &&
      (b.high - b.low) * 2^n == 1

-- Interleave precisions to exercise both cache entries and requests below them.
example : ((List.range 256).all fun v =>
    [6,5,7,24,23,25,0,1,48,12,24].all (channelCheck v)) = true := by
  native_decide

end GamelibTest.SRGBChannel
