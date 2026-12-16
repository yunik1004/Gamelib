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
  let contrast := ([(0,9/2),(1/5,2),(1,3),(1/2,1),(1/4,21)] : List (Rat × Rat)).all fun (ink,r) =>
    let gaps := lowContrast ls bg ink r window
    (List.range 13).all fun t =>
      gaps.any (·.active t) == (window.active t && decide (Contrast.ratio ink (composite ls bg t) < r))
  contrast && ([-1,0,1/4,1/2,3/4,1] : List Rat).all fun cap =>
    let spans := above ls bg cap window
    (List.range 13).all fun t =>
      spans.any (·.active t) == (window.active t && decide (cap < composite ls bg t))

#guard (List.range 625).all check

private def long : Window := ⟨0,10^12,by decide⟩
private def pulse : LightLayer :=
  {slot := long, shade := 1, fade := ⟨10^12,10^12⟩}
#guard edges [pulse] 0 (1/4) long == [(25*10^10+1,75*10^10)]
#guard edges [pulse] 0 (1/2) long == []

private def gaps (layers : List LightLayer) (r : Rat) (w : Window) :=
  (lowContrast layers 0 (1/5) r w).map fun v => (v.start,v.stop)

-- Both exact threshold hits are readable. The opaque mask interrupts the gap.
private def view : Window := ⟨0,81,by decide⟩
private def ramp : LightLayer := {slot := view, shade := 1, fade := {rise := 80}}
#guard gaps [ramp] 4 view == [(2,76)]
#guard gaps [ramp,mask] 4 view == [(2,4),(6,76)]
private def interrupted := lowContrast [ramp,mask] 0 (1/5) 4 view
#guard Window.totalTicks interrupted == 72
#guard Window.continuous interrupted 70
#guard !Window.continuous interrupted 71
#guard gaps [ramp] 4 ⟨9,27,by decide⟩ == [(9,27)]
#guard gaps [{ramp with fade := {rise := 1}}] 4 view == []
#guard gaps [pulse] 2 long ==
  [(75*10^9+1,45*10^10),(55*10^10+1,925*10^9)]
#guard gaps [pulse] 1 long == []
#guard gaps [] (1/2) view == [(0,81)]
#guard (lowContrast [] (-1) 1 2 view).map (fun w => (w.start,w.stop)) == [(0,81)]
#guard (lowContrast [] 0 2 1 view).map (fun w => (w.start,w.stop)) == [(0,81)]

private def screen : Window := ⟨0,21,by decide⟩
private def sky : LightLayer := {slot := screen, shade := 1, fade := {rise := 20}}
private def text : LightLayer := {slot := screen, shade := 1, fade := {rise := 10}}
private def spans (ws : List Window) := ws.map (fun w => (w.start,w.stop))

#guard spans (text.readableRuns [sky] 0 2 screen) == [(2,9)]
#guard spans (text.readableRuns [sky] 0 1 screen) == [(0,21)]
#guard (text.readableRuns [sky] 0 (1/2) screen).isEmpty
#guard (text.readableRuns [sky] 2 1 screen).isEmpty
#guard spans (pulse.readableRuns [] 0 6 long) == [(25*10^10,75*10^10+1)]
#guard spans (text.fadingGaps [sky] 0 2 screen) == [(0,2),(9,21)]
#guard spans (text.fadingGaps [sky] 0 1 screen) == []
#guard spans (text.fadingGaps [sky] 0 (1/2) screen) == [(0,21)]
#guard spans (text.fadingGaps [sky] 2 1 screen) == [(0,21)]
#guard spans (text.fadingGaps [] 0 3 screen) == [(0,1)]
#guard spans (text.fadingGaps [] 0 3 ⟨19,24,by decide⟩) == [(21,24)]
#guard spans (pulse.fadingGaps [] 0 6 long) == [(0,25*10^10),(75*10^10+1,10^12)]

private def checkFades (n : Nat) :=
  let ink := {left with fade := ⟨n%5,n/5%5⟩}
  let scene := {right with fade := ⟨n/25%5,n/125%5⟩}
  let bg := if n%2 == 0 then [scene,mask] else [mask,scene]
  ([1,3/2,2,9/2] : List Rat).all fun r =>
    let readable := ink.readableRuns bg (1/8) r window
    let failures := ink.fadingGaps bg (1/8) r window
    (List.range 13).all fun t =>
      let fg := composite (bg ++ [ink]) (1/8) t
      let ratio := Contrast.ratio fg (composite bg (1/8) t)
      readable.any (·.active t) == (window.active t && decide (r ≤ ratio)) &&
      failures.any (·.active t) == (window.active t && decide (ratio < r))

#guard (List.range 625).all checkFades

end GamelibTest.LightLayer
