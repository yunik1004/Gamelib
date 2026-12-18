import Gamelib.Logic.RuleSuite
import Gamelib.Tactic.Logic
import Lean.Elab.Command
import Lean.Elab.Tactic.Omega

/-! Prove combined game checks and report named counterexamples during elaboration. -/

attribute [game_simps]
  Gamelib.RuleSuite.valid_mk
  Gamelib.RuleSuite.on_iff
  Gamelib.RuleSuite.combine_iff
  Gamelib.RuleSuite.audit_empty_iff
  Gamelib.RuleSuite.mem_repairs
  Gamelib.DesignDoc.mem_repairs

/-- Reduce game rules and close finite or linear arithmetic goals. Supply local
definitions as in `game_verify [shop, price]`. -/
macro "game_verify" "[" defs:ident,* "]" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) [game_simps, $[$defs:ident],*] <;>
    first | assumption | decide | omega))

namespace Gamelib.RuleSuite
open Lean

/-- Use with `run_cmd` to reject the first counterexample. An empty sample
or suite is an error. A successful command checks only the listed cases. -/
def guardCases {K D A : Type} [ToString K] [ToString A] (suite : RuleSuite K D)
    (cases : List (A × D)) : Elab.Command.CommandElabM Unit := do
  if suite.rules.isEmpty then throwError "game check has no rules"
  if cases.isEmpty then throwError "game check has no cases"
  for (a,d) in cases do
    for (k,r) in suite.rules do
      unless r.test d do
        throwError "case '{toString a}' failed rule '{toString k}': {r.message}"

end Gamelib.RuleSuite
