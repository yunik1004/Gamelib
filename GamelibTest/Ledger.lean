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

-- A late shortfall takes precedence over a count mismatch and any later payout.
#guard Exchange.discrepancy? [] [2]
  ((List.replicate 50000 [gain,spend]).flatten ++ [spend,gain]) == some (.unfunded 100000)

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

-- Opening discrepancies precede rejected inputs and have an empty witness.
#guard (book.auditIndexed [1,1]).inspect game [false] == .opening 0 (.count 1 2 0)
#guard (book.auditIndexed [1,1]).findIssue game [false,true] 0 == .found []
#guard (book.auditIndexed []).inspect game [false,true,true] == .rejected 0 0 false
#guard (book.auditIndexed []).inspect game [true,false,true,true] ==
  .failed 3 1 true 2 [] (.count 1 1 2)
#guard (book.auditIndexed []).inspect fixed [true,false,true,true] == .passed 2

#guard (book.auditIndexed []).findIssue game [false,true] 1 == .cutoff
#guard (book.auditIndexed []).findIssue game [false,true] 2 == .found [true,true]
#guard (book.auditIndexed []).findIssue fixed [false,true] 3 == .unreachable

example (opening : List Nat) (actions : List Bool) (limit : Nat) :
    (book.auditIndexed opening).findIssue game actions limit =
      (book.audit opening).findIssue game actions limit := by
  rw [Ledger.auditIndexed_eq]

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

private def move (a b : Nat) := Exchange.transfer a b "gem" 1

#guard Exchange.discrepancy? [(0,"gem")] [(2,"gem")] [move 0 1,move 1 2] == none
#guard Exchange.discrepancy? [(0,"gem")] [(2,"gem")] [move 1 2,move 0 1] ==
  some (.unfunded 0)
#guard Exchange.discrepancy? [(0,"gem")] [(0,"gem")] [move 0 0] == none
#guard Exchange.discrepancy? [] [] [move 0 0] == some (.unfunded 0)
#guard Exchange.discrepancy? [] [] [Exchange.transfer 0 1 "gem" 0] == none

#guard Id.run do
  for a in [:4] do
    for b in [:4] do
      for n in [:5] do
        for first in [:4] do
          for second in [:4] do
            let items := fun x y => List.replicate x (false,0) ++ List.replicate y (true,0)
            let result := Exchange.discrepancy? (items a b) (items first second)
              [Exchange.transfer false true 0 n]
            if result.isNone != (a == first + n && b + n == second) then return false
  return true

-- Exhaust all reported and observed endpoints for one gem and three players.
#guard Id.run do
  for source in [:3] do
    for target in [:3] do
      for sender in [:3] do
        for recipient in [:3] do
          let issue := Exchange.discrepancy? [(source,"gem")] [(target,"gem")]
            [move sender recipient]
          if source != sender then
            if issue != some (.unfunded 0) then return false
          else if target != recipient then
            let expected := if sender == recipient then LedgerIssue.count (sender,"gem") 1 0
              else .count (target,"gem") 0 1
            if issue != some expected then return false
          else if issue.isSome then return false
  return true

end GamelibTest.Ledger
