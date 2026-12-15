import Gamelib.Interaction.LightLayer

namespace GamelibTest.LightLayer
open Gamelib
open Gamelib.LightLayer

private def left : LightLayer := {slot := ⟨1,8,by decide⟩, shade := 1, opacity := 1/2}
private def right : LightLayer := {left with slot := ⟨3,10,by decide⟩}
private def mask : LightLayer := {slot := ⟨4,6,by decide⟩, shade := 0}
private def window : Window := ⟨0,11,by decide⟩
private def edges (ls : List LightLayer) (scene cap : Rat) (w : Window := window) :=
  (above ls scene cap w).map fun v => (v.start,v.stop)

#guard edges [left] 0 (1/2) == []
#guard edges [right] 0 (1/2) == []
#guard edges [left,right] 0 (1/2) == [(3,8)]
#guard edges [left,right,mask] 0 (1/2) == [(3,4),(6,8)]
#guard edges [mask,left,right] 0 (1/2) == [(3,8)]
#guard edges [left,right] 0 (3/4) == []
#guard edges [left,right] 0 (1/2) ⟨5,7,by decide⟩ == [(5,7)]
#guard edges [] 1 0 == [(0,11)]
#guard edges [] 0 0 == []

private def check (n : Nat) :=
  let a := {left with fade := ⟨n%5,n/5%5⟩}
  let b := {right with fade := ⟨n/25%5,n/125%5⟩}
  let c := {mask with opacity := 2/3, opacityValid := by decide +kernel}
  let ls := if n%2 == 0 then [a,b,c] else [c,a,b]
  let bg : Rat := 1/4
  ([-1,0,1/4,1/2,3/4,1] : List Rat).all fun cap =>
    let spans := above ls bg cap window
    (List.range 13).all fun t =>
      spans.any (·.active t) == (window.active t && decide (cap < composite ls bg t))

#guard (List.range 625).all check

private def long : Window := ⟨0,10^12,by decide⟩
private def pulse : LightLayer :=
  {slot := long, shade := 1, fade := ⟨10^12,10^12⟩}
#guard edges [pulse] 0 (1/4) long == [(25*10^10+1,75*10^10)]
#guard edges [pulse] 0 (1/2) long == []

end GamelibTest.LightLayer
