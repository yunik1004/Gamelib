import Gamelib.Tactic
import Lean.Elab.Command

namespace GamelibTest.Tactic
open Lean Lean.Meta

-- Check registration, since importing the declaration alone also makes its name resolve.
run_cmd Elab.Command.liftCoreM do
  let some ext ← getSimpExtension? `game_simps | throwError "missing game_simps"
  let rules ← ext.getTheorems
  for name in [
    ``Gamelib.Assembly.mount_iff, ``Gamelib.Budget.solvent_iff,
    ``Gamelib.Capacity.overloads_iff, ``Gamelib.Chain.invariantLaw_iff,
    ``Gamelib.Check.validate_iff, ``Gamelib.Contest.balancedNash_iff,
    ``Gamelib.Contest.nash_iff, ``Gamelib.Cover.exactFit_iff,
    ``Gamelib.Cover.solve_iff, ``Gamelib.Cover.validate_iff,
    ``Gamelib.CuePlan.issues_iff,
    ``Gamelib.Cursor.resume_ticks, ``Gamelib.Graph.accepts_iff,
    ``Gamelib.Growth.firstJump_iff, ``Gamelib.Inventory.add_iff,
    ``Gamelib.Lasso.followsIndexed_eq, ``Gamelib.Lasso.strongFair_iff,
    ``Gamelib.Model.atom_iff, ``Gamelib.Model.deadlocks_iff,
    ``Gamelib.Model.indexedValid_eq, ``Gamelib.Model.valid_iff,
    ``Gamelib.Motion.Frame.roundTrip, ``Gamelib.Motion.Frame.world_localPoint,
    ``Gamelib.Rate.compose_apply, ``Gamelib.Rect.findSpace_iff,
    ``Gamelib.Rulebook.audit_iff, ``Gamelib.Session.reconnect_iff,
    ``Gamelib.Specification.combine_iff, ``Gamelib.Specification.ofChecks_iff,
    ``Gamelib.Specification.on_iff, ``Gamelib.Template.derive_build
  ] do
    unless rules.isLemma (.decl name) do
      throwError "missing game_simps rule {name}"

example {C I : Type} [DecidableEq C] (allowed : I → List (List C)) (spare : C → Bool)
    (board : List C) (items : List I) (ps : List (List C))
    (ok : (Gamelib.Cover.validate? allowed board items ps spare).isSome) :
    ps.flatten.Nodup := by
  simp only [game_simps] at ok
  exact ok.2.2.1

end GamelibTest.Tactic
