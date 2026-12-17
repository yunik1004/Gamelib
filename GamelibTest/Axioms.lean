import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Gamelib

/-! Check the compiled library, including dependencies hidden behind imported theorems. -/

namespace GamelibTest.Axioms
open Lean

private def unexpected (axioms : Array Name) : Array Name :=
  axioms.filter fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound

#guard unexpected #[] == #[]
#guard unexpected #[``Classical.choice, ``propext, ``Quot.sound] == #[]
#guard unexpected #[``propext, ``sorryAx, `Example.postulate] == #[``sorryAx, `Example.postulate]

-- Select by the defining module so private declarations and declarations outside
-- the Gamelib namespace receive the same checks as the public API.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `Gamelib do continue
    let extra := unexpected (← collectAxioms decl)
    unless extra.isEmpty do
      throwError "{mod}: {decl} depends on unexpected axioms {extra}"
    checked := checked + 1
  if checked == 0 then throwError "No gamelib declarations were checked"

end GamelibTest.Axioms
