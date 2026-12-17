import Gamelib.Verification.LoopRoute.Basic

namespace GamelibTest.LoopRecording
open Gamelib

-- No hash table is needed to check a supplied recording.
private inductive Page where
  | closed | left | right
  deriving DecidableEq

private def menu : System Page Nat Unit where
  initial := .closed
  step s a := match s,a with
    | .closed,0 => some ⟨.left,[()]⟩
    | .left,1 => some ⟨.right,[]⟩
    | .right,2 => some ⟨.left,[]⟩
    | .left,3 => some ⟨.left,[()]⟩
    | _,_ => none

private def silent (_ : Page) (_ : Nat) (c : Change Page Unit) := c.signals.isEmpty
private def keys := [0,1,2,3]

#guard menu.checkRun silent [] [] []
#guard !menu.checkLoop silent [] [] []
#guard menu.checkRun silent keys [0] [1]
#guard !menu.checkLoop silent keys [0] [1]
#guard menu.checkLoop silent keys [0] [1,2]
#guard menu.checkLoop silent keys [0,3] [1,2]
#guard !menu.checkLoop silent keys [0] [3]
#guard !menu.checkRun silent keys [0] [3]
#guard !menu.checkRun silent keys [1] []
#guard !menu.checkRun silent keys [0] [2]
#guard !menu.checkLoop silent [1,2] [0] [1,2]
#guard !menu.checkLoop silent [0,1] [0] [1,2]

private theorem cycle : menu.Loops silent keys [0] [1,2] :=
  (menu.checkLoop_iff silent keys [0] [1,2]).mp (by decide)

example (n : Nat) :
    menu.HasRun silent keys [0] (List.replicate n [1,2]).flatten :=
  cycle.repeatRun menu silent n

example (cap : Nat) :
    ∃ path, menu.ExceedsRun silent keys cap path ∧ path.length = 1 + cap + 1 :=
  cycle.exceedsRun menu silent cap

-- A recorded run needs no equality test on the state.
example {S : Type} (m : System S Nat Unit) (keep : S → Nat → Change S Unit → Bool)
    (actions setup run : List Nat) :
    m.checkRun keep actions setup run ↔ m.HasRun keep actions setup run :=
  m.checkRun_iff keep actions setup run

end GamelibTest.LoopRecording
