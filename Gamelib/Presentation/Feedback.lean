import Gamelib.Presentation.Text
import Gamelib.Presentation.Feedback.Catalog
import Gamelib.Presentation.Feedback.Rules
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Presentation.Feedback.Timing
import Gamelib.Presentation.Feedback.Alignment
import Gamelib.Presentation.Feedback.FirstOffset
import Gamelib.Presentation.Feedback.OffsetCount
import Gamelib.Presentation.Feedback.Slack
import Gamelib.Presentation.Feedback.Audio
import Gamelib.Presentation.Feedback.Animation

/-!
# Check responses to game events

A cue identifies its triggering occurrence, output channel and asset.
Use `Gamelib.CuePlan.issues` to find missing bindings, timing failures and
unexpected outputs. A recording can satisfy several overlapping rules with
one cue. Give repeated triggers distinct occurrence IDs when each one needs
a separate response.
-/
