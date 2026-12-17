import Gamelib.Time.Schedule.Debounce.Stream

namespace GamelibTest.DebouncePrune
open Gamelib

private abbrev State := Timeline.Debouncer Nat
private abbrev Rows := Timeline Nat Nat
private def start : State := {}

#guard (start.prune 3).size == 0 && (start.prune 3).through == none

-- The suppressed hit advances time to 3. Key 0 expires exactly then.
private def sample := start.push id 3 [⟨0,0⟩,⟨1,1⟩,⟨3,1⟩]
#guard sample.any fun (state,_) =>
  let pruned := state.prune 3
  state.size == 2 && state.lastAccepted? 1 == some 1 &&
    pruned.through == some 3 && pruned.size == 1 &&
    pruned.lastAccepted? 0 == none && pruned.lastAccepted? 1 == some 1 &&
    (pruned.prune 3).size == 1

private def next (s : State) (gap : Nat) (xs : Rows) :=
  (s.push id gap xs).map Prod.snd

#guard sample.any fun (state,_) =>
  next (state.prune 3) 3 [⟨3,0⟩,⟨3,1⟩,⟨4,1⟩] == some [⟨3,0⟩,⟨4,1⟩]
#guard sample.any fun (state,_) =>
  let cleared := state.prune 0
  cleared.size == 0 && cleared.through == some 3 &&
    (next cleared 0 [⟨2,7⟩]).isNone && next cleared 0 [⟨3,1⟩,⟨3,1⟩] == some [⟨3,1⟩,⟨3,1⟩]

-- Increasing the gap after pruning can make a discarded timestamp relevant again.
#guard sample.any fun (state,_) =>
  next state 4 [⟨3,0⟩] == some [] && next (state.prune 3) 4 [⟨3,0⟩] == some [⟨3,0⟩]

private def histories : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | n+1 =>
    let tails := histories n
    [0,1,2].flatMap fun delay => [0,1].flatMap fun k => tails.map ((delay,k) :: ·)

-- An empty list leaves the table alone. A single empty batch still prunes it.
#guard sample.any fun (state,_) =>
  (state.pushBatches id 3 []).any fun (next,rows) =>
    rows.isEmpty && next.size == 2 && next.lastAccepted? 0 == some 0 && next.through == some 3
#guard sample.any fun (state,_) =>
  (state.pushBatches id 3 [[]]).any fun (next,rows) =>
    rows.isEmpty && next.size == 1 && next.lastAccepted? 0 == none && next.through == some 3

#guard sample.any fun (state,_) =>
  (state.pushBatches id 3 [[⟨3,1⟩,⟨3,0⟩],[⟨4,1⟩]]).any fun (next,rows) =>
    rows == [⟨3,0⟩,⟨4,1⟩] && next.lastAccepted? 1 == some 4
#guard (start.pushBatches id 3 [[⟨0,0⟩,⟨2,0⟩],[],[⟨1,1⟩],[⟨4,0⟩]]).isNone
#guard (start.pushBatches id 0 [[⟨1,0⟩],[⟨3,1⟩,⟨2,0⟩]]).isNone
#guard (start.pushBatches id 2 [[⟨0,0⟩,⟨1,0⟩],[⟨1,1⟩,⟨2,0⟩],[],[⟨2,1⟩]]).any fun (s,rows) =>
  rows == [⟨0,0⟩,⟨1,1⟩,⟨2,0⟩] && s.through == some 2 && s.size == 2

private def timeline (events : List (Nat × Nat)) : Rows :=
  let (_,rev) := events.foldl (fun (t,rows) (delay,k) =>
    (t+delay,⟨t+delay,k⟩ :: rows)) (0,([] : Rows))
  rev.reverse

private def compare (xs : Rows) (gap : Nat) :=
  (start.push id gap xs).any fun (full,expected) =>
    (start.pushBatches id gap (xs.map List.singleton)).any fun (state,out) =>
      let pruned := full.prune gap
      out == expected && state.through == full.through && state.size == pruned.size &&
        [0,1].all fun k => state.lastAccepted? k == pruned.lastAccepted? k

#guard (List.range 6).all fun n => (histories n).all fun events =>
  (List.range 4).all (compare (timeline events))

#guard (start.push id 3 ((List.range 100000).map fun i => ⟨i,i⟩)).any fun (state,_) =>
  let pruned := state.prune 3
  state.size == 100000 && pruned.size == 3 && pruned.lastAccepted? 99996 == none &&
    pruned.lastAccepted? 99997 == some 99997 && pruned.through == some 99999

end GamelibTest.DebouncePrune
