import Gamelib.Core.Foundation.Checks
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Presentation.Template
import Gamelib.Tactic.Attr

/-! Template edits, cue plan issues and assembly mounts. -/

attribute [game_simps]
  Gamelib.Template.derive_build
  Gamelib.CuePlan.issues_iff
  Gamelib.Assembly.mount_iff
