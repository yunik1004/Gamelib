import Gamelib.Core.Foundation.Checks
import Gamelib.Core.Foundation.Types
import Gamelib.Logic.Basic
import Gamelib.Logic.Specification
import Gamelib.Tactic.Attr

/-! Graph acceptance, design requirements and rulebook audits. -/

attribute [game_simps]
  Gamelib.Specification.combine_iff
  Gamelib.Specification.on_iff
  Gamelib.Specification.ofChecks_iff
  Gamelib.Rulebook.audit_iff
  Gamelib.Graph.accepts_iff
