import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Sequence

namespace GamelibTest.Presentation
open Gamelib

private def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

private def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]
#guard dag.issues.isEmpty
#guard dag.needs 1 [1,1] (· == 3)
#guard (dag.resolve 1 [3]).isNone

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]
#guard loop.issues == [.cycle [2,3,2]]
private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]
#guard invalid.issues == [.duplicate 2, .occupied 1 0, .missing 1 0 3]

private def art : Asset Nat RGB := ⟨1,"base",⟨0,1,2⟩⟩
#guard (art.variant 2 (fun c => {c with red := 3})).content == ⟨3,1,2⟩
#guard art.content.red == 0

private def sequence : Sequence Nat Nat := ⟨[(1,2),(2,0)],3⟩
private def cues := sequence.fromTime 5
#guard cues.map Timed.atTime == [5,7,7]
#guard (cues.expand (fun v => [⟨3-v,v⟩])).map Timed.event == [1,3,2]

end GamelibTest.Presentation
