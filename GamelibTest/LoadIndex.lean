import Gamelib.Time.LoadIndex

namespace GamelibTest.LoadIndex
open Gamelib

private def tasks : List (Booking Bool Nat) :=
  [⟨true,5,⟨1,4,by decide⟩⟩,⟨false,100,⟨1,6,by decide⟩⟩,⟨true,2,⟨3,8,by decide⟩⟩,
   ⟨true,3,⟨4,9,by decide⟩⟩,⟨true,8,⟨8,10,by decide⟩⟩]

private def c : Capacity Nat := ⟨4,id⟩
private def span (a d : Nat) : Window := ⟨a,a+d+1,by omega⟩
private def windows :=
  (List.range 6).flatMap fun a => (List.range 4).map (span a)

-- Compare two successive additions against explicit sampling. Read the
-- original and intermediate indices again after each update.
private def check (stop : Nat) (w v : Window) :=
  let base := Gamelib.LoadIndex.build c true tasks stop
  let one := base.add w 6
  let two := one.add v 3
  windows.all fun query =>
    let ticks := (List.range stop).filter query.active
    let scan := fun f : Nat → Nat => (ticks.map f).max?.getD 0
    let before := c.loadAt true tasks
    let middle := fun t => before t + if w.active t then 6 else 0
    let final := fun t => middle t + if v.active t then 3 else 0
    let earliest := fun limit =>
      (ticks.find? fun t => limit < final t).map fun t => (t,final t)
    base.peakDuring query == scan before &&
      one.peakDuring query == scan middle &&
      two.peakDuring query == scan final &&
    [0,4,7,10,16].all fun limit => two.firstExcess query limit == earliest limit

example : ([0,1,3,6,10].all fun stop =>
    windows.all fun w => windows.all (check stop w)) = true := by native_decide

private def late := (Gamelib.LoadIndex.empty (10^60)).add (span (10^55) 4) 13
private def both := late.add ⟨0,10^60,by decide⟩ 7

#guard both.peakDuring (span (10^55+4) 5) == 20
#guard both.peakDuring (span (10^55+5) 5) == 7
#guard late.peakDuring (span (10^55+5) 5) == 0
#guard both.peakDuring (span (10^60) 1) == 0
#guard (both.add (span 1 1) 0).peakDuring (span 1 1) == 7

#guard both.firstExcess (span 0 (10^60)) 7 == some (10^55,20)
#guard both.firstExcess (span (10^55+2) 8) 7 == some (10^55+2,20)
#guard both.firstExcess (span 0 (10^55-1)) 7 == none
#guard both.firstExcess (span 0 (10^60)) 20 == none
#guard both.firstExcess (span (10^60) 20) 0 == none

end GamelibTest.LoadIndex
