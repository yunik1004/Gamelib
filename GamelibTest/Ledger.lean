import Gamelib.Verification.Ledger

namespace GamelibTest.Ledger
open Gamelib

private def gain : Exchange Nat := ⟨[],[(1,1)]⟩
private def spend : Exchange Nat := ⟨[(1,1)],[]⟩

#guard Exchange.discrepancy? [1,2] [2,1] [] == none
#guard Exchange.discrepancy? [] [] [gain,spend] == none
#guard Exchange.discrepancy? [] [] [spend,gain] == some (.unfunded 0)
#guard Exchange.discrepancy? [1] [] [spend,spend,gain] == some (.unfunded 1)
#guard Exchange.discrepancy? [] [] [gain] == some (.count 1 1 0)
#guard Exchange.discrepancy? [1] [1,1] [] == some (.count 1 1 2)
#guard Exchange.discrepancy? [1] [2] [] == some (.count 1 1 0)
#guard Exchange.discrepancy? [] [] [⟨[(1,1)],[(1,1)]⟩] == some (.unfunded 0)
#guard Exchange.discrepancy? [1,1] [2] [⟨[(1,1),(1,1)],[(2,1)]⟩] == none

private def game : System Nat Bool Bool where
  initial := 0
  step s a := match s,a with
    | 0,true => some ⟨1,[true]⟩
    | 0,false => none
    | 1,true => some ⟨2,[]⟩
    | 1,false => some ⟨0,[false]⟩
    | _,_ => none

private def book : Ledger Nat Bool Nat where
  items s := List.replicate s 1
  entries gainItem := [if gainItem then gain else spend]

#guard book.findIssue game [false,true] 1 == .cutoff
#guard book.findIssue game [false,true] 2 == .found [true,true]
#guard book.diagnose game [true,false,true,true] == some (.count 1 1 2)
#guard book.diagnose game [false,true,true] == none
private def fixed : System Nat Bool Bool := {game with
  step := fun s a => if a && s == 1 then some ⟨2,[true]⟩ else game.step s a}
#guard book.findIssue fixed [false,true] 3 == .unreachable

-- Compare ordered debits and credits with direct signed balances.
private def compare : Bool := Id.run do
  for before in [:4] do
    for after in [:4] do
      for code in [:64] do
        let mut balance := Int.ofNat before
        let mut steps := []
        let mut issue : Option (LedgerIssue Nat) := none
        for i in [:6] do
          let plus := code.testBit i
          steps := (if plus then gain else spend) :: steps
          balance := balance + (if plus then 1 else -1)
          if balance < 0 && issue.isNone then issue := some (.unfunded i)
        if issue.isNone && balance.toNat != after then issue := some (.count 1 balance.toNat after)
        if Exchange.discrepancy? (List.replicate before 1) (List.replicate after 1)
            steps.reverse != issue then return false
  return true

#guard compare

end GamelibTest.Ledger
