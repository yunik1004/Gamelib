import Gamelib.Time.Settings.Windows

namespace GamelibTest.SettingsWindows
open Gamelib

-- Each assignment sets one absolute alarm tick. An assignment can supersede
-- a pending alarm or set a tick that has already passed.
private def alarm (tick : Nat) (part : Window) :=
  if part.active tick then some tick else none

private theorem inside (tick : Nat) (part : Window) (t : Nat)
    (hit : alarm tick part = some t) : part.active t := by
  unfold alarm at hit
  split at hit
  · cases hit
    assumption
  · cases hit

private def query := Window.mk 1 6
private def first (changes : Timeline Nat Nat) :=
  Timed.firstFailureWithin? 8 changes alarm query inside

#guard first [] == none
#guard first [⟨1,1⟩] == some 1
#guard first [⟨1,5⟩] == some 5
#guard first [⟨1,6⟩] == none
#guard first [⟨4,4⟩,⟨2,2⟩,⟨2,5⟩] == some 4
#guard first [⟨0,2⟩,⟨2,0⟩] == none

private def agrees (n : Nat) :=
  let changes : Timeline Nat Nat := [⟨n%7,n/7%7⟩,⟨n/49%7,n/343%7⟩]
  let expected := (List.range' 1 5).find? fun t => Timed.valueAt 8 changes t == t
  first changes == expected && Timed.firstFailure? 8 changes alarm query == expected

#guard (List.range 2401).all agrees

-- An unrestricted callback can report ticks outside its own part. Preserve
-- the minimum even if a later part reports an earlier tick.
#guard Timed.firstFailure? 5 [⟨3,1⟩] (fun t _ => some t) query == some 1

private def levels : Timeline Nat Nat :=
  [⟨6,0⟩,⟨2,3⟩,⟨0,7⟩,⟨2,4⟩,⟨4,4⟩,⟨9,5⟩]

-- A write at the exclusive stop does not affect the last part. Repeating the
-- same value still splits the query for callbacks that inspect the part.
#guard Timed.firstFailure? 0 levels (fun v part =>
  if v == 4 && part.start == 4 then some part.start else none) query == some 4
#guard Timed.matchRuns 0 levels false [⟨2,true⟩,⟨4,false⟩,⟨4,true⟩]
  (fun v on => on && v == 4) query == [Window.mk 2 6]
#guard Timed.selectRuns 0 levels (fun v =>
  if v == 4 then [Window.mk 5 8,Window.mk 1 3] else []) query ==
  [Window.mk 2 3,Window.mk 5 6]

private def longQuery : Window := Window.mk 0 100000
private def longScan (ticks : List Nat) : Bool :=
  let changes := ticks.map fun t => Timed.mk t (t+1)
  let runs := Timed.matchRuns 0 changes () [] (fun v _ => v % 2 == 1) longQuery
  runs.length == 50000 && runs.head? == some (Window.mk 0 1) &&
    runs.getLast? == some (Window.mk 99998 99999) &&
    Timed.firstFailureWithin? 0 changes alarm longQuery inside == none &&
    Timed.firstFailure? 0 changes (fun v _ => some (100000-v)) longQuery == some 0

#guard longScan (List.range 100000)

end GamelibTest.SettingsWindows
