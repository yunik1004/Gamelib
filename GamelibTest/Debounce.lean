import Gamelib.Time.Schedule.Debounce.Indexed

namespace GamelibTest.Debounce
open Gamelib

private abbrev Rows := Timeline Nat Nat
private def key (value : Nat) := value % 2

-- Visit ticks in order, retain input order within each tick and compare
-- each candidate with every previously accepted event.
private def reference (gap : Nat) (xs : Rows) : Rows :=
  let ticks := List.range ((xs.map Timed.atTime).foldl max 0 + 1)
  let ordered := ticks.flatMap fun t => xs.filter (·.atTime == t)
  ordered.foldl (fun kept e =>
    if kept.all (fun prev =>
      key prev.event != key e.event || gap ≤ e.atTime - prev.atTime)
    then kept ++ [e] else kept) []

private def agree (gap : Nat) (xs expected : Rows) :=
  Timeline.debounce key gap xs == expected &&
    Timeline.debounceIndexed key gap xs == expected

private def scrambled : Rows :=
  [⟨6,10⟩,⟨1,2⟩,⟨0,4⟩,⟨0,2⟩,⟨2,6⟩,⟨3,8⟩,⟨0,1⟩,⟨1,3⟩,⟨5,5⟩]

#guard agree 3 scrambled [⟨0,4⟩,⟨0,1⟩,⟨3,8⟩,⟨5,5⟩,⟨6,10⟩]
#guard agree 0 scrambled [⟨0,4⟩,⟨0,2⟩,⟨0,1⟩,⟨1,2⟩,⟨1,3⟩,⟨2,6⟩,⟨3,8⟩,⟨5,5⟩,⟨6,10⟩]
#guard agree 0 [⟨1,2⟩,⟨1,2⟩] [⟨1,2⟩,⟨1,2⟩]
#guard agree 1 [⟨1,2⟩,⟨1,2⟩] [⟨1,2⟩]
#guard agree (10^20) [⟨10^20,4⟩,⟨10^20-1,2⟩,⟨0,0⟩] [⟨0,0⟩,⟨10^20,4⟩]

private structure Colliding where
  value : Nat
  deriving DecidableEq

private instance : Hashable Colliding := ⟨fun _ => 0⟩

#guard Timeline.debounceIndexed (fun e => Colliding.mk (key e)) 3 scrambled ==
  [⟨0,4⟩,⟨0,1⟩,⟨3,8⟩,⟨5,5⟩,⟨6,10⟩]

private def traces : Nat → List Rows
  | 0 => [[]]
  | n+1 =>
    let choices : Rows := [⟨0,0⟩,⟨0,2⟩,⟨0,1⟩,⟨1,2⟩,⟨1,3⟩,⟨2,4⟩,⟨3,5⟩]
    let tails := traces n
    choices.flatMap fun x => tails.map (x :: ·)

#guard (List.range 6).all fun n => (traces n).all fun xs =>
  (List.range 4).all fun gap => agree gap xs (reference gap xs)

private def wave (tick : Nat) : Rows := (List.range 50000).map (Timed.mk tick)

#guard Timeline.debounceIndexed id 2 (wave 2 ++ wave 1 ++ wave 0) == wave 0 ++ wave 2

end GamelibTest.Debounce
