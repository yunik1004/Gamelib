import Gamelib.Tactic.RuleSuite

namespace GamelibTest.VerifyRules
open Gamelib

def stock : RuleSuite String Nat := ⟨[("stock",⟨"reserve one item",fun n => n ≥ 1⟩)]⟩
def cap : RuleSuite String Nat := ⟨[("cap",⟨"at most five items",fun n => n ≤ 5⟩)]⟩
def shop := stock.combine cap

example (a b : Nat) (h : a < b) : a+1 ≤ b := by game_verify []
example (n : Nat) (h : n < 5) : shop.valid (n+1) := by game_verify [shop,stock,cap]
example : shop.audit [("min",1),("max",5)] = [] := by game_verify [shop,stock,cap]
run_cmd shop.guardCases [("min",1),("max",5)]
/-- error: case 'bonus' failed rule 'cap': at most five items -/
#guard_msgs in
run_cmd shop.guardCases [("min",1),("bonus",6)]
/-- error: game check has no cases -/
#guard_msgs in
run_cmd shop.guardCases ([] : List (String × Nat))

end GamelibTest.VerifyRules
