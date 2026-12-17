import Gamelib.Time.Schedule.Debounce.Stream

namespace GamelibTest.DebounceStream
open Gamelib

private abbrev Rows := Timeline Nat Nat
private def key (n : Nat) := n % 2
private def start : Timeline.Debouncer Nat := {}

private def deliver (gap : Nat) (chunks : List Rows) : Option (Option Nat × Rows) := do
  let (final,rows) ← chunks.foldlM (fun (state,prior) chunk => do
    let (next,kept) ← state.push key gap chunk
    return (next,prior ++ kept)) (start,([] : Rows))
  return (final.through,rows)

#guard deliver 5 [[],[]] == some (none,[])
#guard deliver 5 [[⟨2,0⟩],[⟨6,2⟩],[]] == some (some 6,[⟨2,0⟩])
-- The suppressed event at tick 6 advances the stream clock but leaves the
-- last accepted event for key 0 at tick 2.
#guard (deliver 5 [[⟨2,0⟩,⟨6,2⟩],[],[⟨5,1⟩]]).isNone
#guard (deliver 5 [[⟨2,0⟩,⟨6,2⟩,⟨5,2⟩]]).isNone
#guard (deliver 0 [[⟨1,0⟩],[⟨2,1⟩,⟨1,1⟩]]).isNone
#guard deliver 5 [[⟨2,0⟩,⟨6,2⟩],[],[⟨6,1⟩,⟨7,4⟩]] ==
  some (some 7,[⟨2,0⟩,⟨6,1⟩,⟨7,4⟩])
#guard deliver 1 [[⟨0,4⟩],[⟨0,2⟩,⟨0,1⟩],[⟨0,3⟩]] ==
  some (some 0,[⟨0,4⟩,⟨0,1⟩])
#guard deliver 0 [[⟨0,4⟩],[⟨0,2⟩,⟨0,1⟩],[⟨0,3⟩]] ==
  some (some 0,[⟨0,4⟩,⟨0,2⟩,⟨0,1⟩,⟨0,3⟩])

private def traces : Nat → List Rows
  | 0 => [[]]
  | n+1 =>
    let alphabet : Rows := [⟨0,0⟩,⟨0,2⟩,⟨0,1⟩,⟨1,2⟩,⟨2,3⟩,⟨3,4⟩]
    let tails := traces n
    alphabet.flatMap fun e => tails.map (e :: ·)

private def compare (xs : Rows) (gap : Nat) :=
  let expected := if xs.Pairwise (fun a b => a.atTime ≤ b.atTime) then
      some (xs.getLast?.map Timed.atTime,Timeline.debounce key gap xs)
    else none
  let one := deliver gap [xs]
  one == expected && (List.range (xs.length+1)).all fun i =>
    deliver gap [xs.take i,[],xs.drop i] == one

#guard (List.range 5).all fun n => (traces n).all fun xs => (List.range 4).all (compare xs)

end GamelibTest.DebounceStream
