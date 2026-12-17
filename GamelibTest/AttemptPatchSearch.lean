import Gamelib.Verification.AttemptPatch.Search

namespace GamelibTest.AttemptPatchSearch
open Gamelib

-- The final coin buys a guaranteed win. The patch adds a second winning
-- ticket to that draw without changing the probability of winning.
private def chest (patched : Bool) : AttemptPolicy Bool where
  goal := id
  choose _ coins _ :=
    if coins == 1 then
      some ⟨1,if patched then ⟨[(true,2)],by decide⟩ else .certain true⟩
    else some ⟨1,⟨[(true,1),(false,2)],by decide⟩⟩

private def live := chest false
private def patch := chest true

#guard live.followTickets 3 3 false [] == some ⟨false,0,0⟩
#guard live.followTickets 3 3 false [2,1] == some ⟨false,2,2⟩
#guard live.followTickets 3 3 false [2,1,0] == some ⟨true,3,3⟩
#guard live.followTickets 3 3 false [2,1,1] == none
#guard patch.followTickets 3 3 false [2,1,1] == some ⟨true,3,3⟩
#guard live.followTickets 3 3 false [3,0] == none
#guard live.followTickets 3 3 false [0,1] == none
#guard live.followTickets 3 2 false [2,1,0] == none
#guard live.followTickets 0 3 false [0] == none

#guard live.firstChange patch 3 3 false ==
  some ⟨[1,1],⟨false,2,2⟩,.ticket 1 none (some true)⟩
#guard live.exposureChance patch 3 3 false == 4/9
#guard live.firstChange patch 3 2 false == none
#guard live.exposureChance patch 3 2 false == 0

private def longLimit : Nat := 10^20

-- Both policies stop immediately without a coin. With one coin their first offers differ.
#guard live.firstChange patch 0 longLimit false == none
#guard (live.exposure patch 0 longLimit false).rates == [(none,1)]
#guard live.firstChange patch 1 longLimit false ==
  some ⟨[],⟨false,0,0⟩,.ticket 1 none (some true)⟩
#guard (live.exposure patch 1 longLimit false).rates ==
  [(some (⟨false,0,0⟩,.ticket 1 none (some true)),1)]

-- Only two consecutive misses reach the changed offer. Each draw has two
-- losing tickets out of three, so four of nine ticket pairs expose the patch.
#guard live.firstChange patch 3 longLimit false ==
  some ⟨[1,1],⟨false,2,2⟩,.ticket 1 none (some true)⟩
#guard (live.exposure patch 3 longLimit false).rates ==
  [(none,5/9),(some (⟨false,2,2⟩,.ticket 1 none (some true)),4/9)]
#guard live.exposureChance patch 3 longLimit false == 4/9
#guard live.firstChange live 3 longLimit false == none
#guard (live.exposure live 3 longLimit false).rates == [(none,1)]

example {S : Type} (policy : AttemptPolicy S) (budget limit : Nat) (start : S)
    (tickets : List Nat) (t : Nat)
    (invalid : policy.followTickets budget limit start tickets = none) :
    policy.followTickets budget limit start (tickets ++ [t]) = none := by
  rw [AttemptPolicy.followTickets_snoc,invalid]
  rfl

end GamelibTest.AttemptPatchSearch
