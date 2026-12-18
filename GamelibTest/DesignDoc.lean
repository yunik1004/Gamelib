import Gamelib.Logic.DesignDoc

namespace GamelibTest.DesignDoc
open Gamelib Gamelib.DesignDoc

private def within : Check Nat := ⟨"Maximum cooldown", (· ≤ 5)⟩
private def enough : Check Nat := ⟨"Minimum cooldown", (· ≥ 2)⟩
private def nonnegative : Requirement Nat := ⟨"Nonnegative",fun n => 0 ≤ n⟩
private def rows := [
  requirement 0 nonnegative (.proof "Nat.zero_le" Nat.zero_le),
  checked 1 within "sample A" [1,3,5],
  checked 2 within "sample B" [6,3,6],
  checked 3 within "empty" [],
  requirement 4 nonnegative .pending,
  parameter 5 "Price" "coins" (⟨1/2⟩ : Quantity Unit Rat)]
#guard coverage rows == ⟨1,1,1,2⟩
#guard (rows[2]?).bind (·.content.status?) == some (.tested "sample B" 3 [0,2])
#guard repairs [within,enough] [("low",1),("min",2),("max",5),("high",6)] ==
  [("min",2),("max",5)]
example : True := by
  fail_if_success have _forged : Content := .requirement ⟨.proved "unverified"⟩
  trivial

end GamelibTest.DesignDoc
