import Gamelib
open Gamelib
namespace GamelibTest
-- Synthetic boundary cases for reusable library functions.
def rewards : Distribution Nat := ⟨[(0,1),(10,3),(99,0)],by decide⟩
#guard rewards.expectation (fun n => n) == 15/2
#guard rewards.probability (· > 0) == 3/4
def recipe : Exchange Nat := ⟨[(1,2),(1,2)],[(1,9)]⟩
#guard (recipe.settle (fun _ => 3)).isNone
#guard (recipe.settle (fun _ => 4)).map (· 1) == some 9
#guard collectRound [1,2] 3 [⟨2,3,8⟩,⟨1,3,9⟩] == some [(1,9),(2,8)]
#guard (collectRound [1,2] 3 [⟨2,3,8⟩,⟨2,3,9⟩]).isNone
#guard (collectRound [1,2] 3 [⟨2,2,8⟩,⟨1,3,9⟩]).isNone
#guard (collectRound [1,2] 3 [⟨2,3,8⟩,⟨9,3,9⟩]).isNone
#guard Memory.recall ⟨"sound",10⟩ 9 == some "sound"
#guard Memory.recall ⟨"sound",10⟩ 10 == none
#guard conflictsWith ⟨1, "A", {start := 1, stop := 3}⟩ ⟨1,"B",{start := 2, stop := 5}⟩
def art : Asset Nat RGB := ⟨1,"base",⟨0,1,2⟩⟩
#guard (art.variant 2 (fun c => {c with red := 3})).content == ⟨3,1,2⟩
#guard art.content.red == 0
end GamelibTest
