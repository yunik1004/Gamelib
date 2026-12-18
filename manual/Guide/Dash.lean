import VersoManual
import Gamelib.Simulation.ClockCues
import Gamelib.Presentation.CuePlayback
import Gamelib.Time.VoiceStealing.Grouped
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Presentation.Feedback.Timing
import Gamelib.Presentation.Feedback.Alignment
import Gamelib.Presentation.Feedback.FirstOffset
import Gamelib.Presentation.Feedback.OffsetCount
import Gamelib.Presentation.Feedback.Slack

open Verso.Genre Manual InlineLean
open Gamelib

#doc (Manual) "Show a dash recharge on the HUD" =>
%%%
tag := "dash"
%%%

A player spends two dash charges at tick 0.
Each charge takes three ticks to return.
When both return, flash the HUD and play a chime once each, even if the player spends both charges on the same tick.

All times use the same tick unit.

# Record the inputs
%%%
tag := "dash-record-inputs"
%%%

Each accepted input emits the number of charges spent.
The player can spend both charges again at tick 3.
An attempt at tick 2 fails.

Import `Gamelib.Simulation.ClockCues`, `Gamelib.Presentation.Feedback.Plan`, `Gamelib.Presentation.Feedback.Timing`, `Gamelib.Presentation.Feedback.Alignment`, `Gamelib.Presentation.Feedback.FirstOffset`, `Gamelib.Presentation.Feedback.OffsetCount`, `Gamelib.Presentation.Feedback.Slack`, `Gamelib.Presentation.CuePlayback`, `Gamelib.Time.VoiceStealing.Grouped`.

```lean
open Gamelib

def dash : Recharge := ⟨2,3,by decide⟩
def game :
    Gamelib.System (Recharge.Parallel dash) Nat Nat :=
  ⟨dash.parallelFull,fun s n =>
    (s.spend? n).map fun after => ⟨after,[n]⟩⟩

def attempt (tick : Nat) :=
  let start :=
    game.clockedRecording (.parallelRecharge dash)
  start.resume [⟨0,1⟩,⟨0,1⟩,⟨tick,2⟩]

#guard (attempt 2).toOption.isNone
#guard (attempt 3).toOption.isSome
```

# Find the return ticks
%%%
tag := "dash-return-ticks"
%%%

The clock emits a single restoration signal before the input at tick 3.
Reading the charge count only after that input would miss the return.
The second batch returns at tick 6.

Continue in the same file.

```lean
def returns := (attempt 3).toOption.map fun record =>
  let events := record.readCues (.parallelRestored dash) 0 7
  events.filterMap fun event =>
    match event.event with
    | .inl _ => some event.atTime
    | .inr _ => none

#guard returns == some [3,6]
```

The read window includes tick 0 and excludes tick 7.
The check above covers one recording.
For a guarantee about arbitrary states, use the forecast theorem.

{docstring Gamelib.System.Clock.Cues.parallelRestored_due}

# Check the flashes
%%%
tag := "dash-check-flashes"
%%%

Use the restoration tick as the occurrence ID because the clock emits at most one return signal per tick.
The HUD may flash immediately or one tick later.
Each rule requires exactly one flash.

Continue in the same file.

```lean
def flashRule (tick : Nat) : CueRule Nat String String :=
  ⟨⟨tick,tick⟩,"hud",["ready"],
    ⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩

def flashes (ticks : List Nat) :
    CuePlan Nat String String :=
  ⟨⟨[("ready",["hud"])]⟩,ticks.map flashRule⟩

def flash (cause tick : Nat) :
    Timed Nat (Cue Nat String String) :=
  ⟨tick,⟨cause,"hud","ready"⟩⟩

#guard returns.any fun ticks =>
  (flashes ticks).accepts 7 [flash 3 4,flash 6 6]

#guard returns.any fun ticks =>
  !(flashes ticks).accepts 7 [flash 3 3,flash 3 4,flash 6 6]
```

The first trace passes at the latest allowed tick for the first flash.
The second fails because two flashes refer to the same return.
The check covers cue timing, count and asset binding.
It does not measure the visibility of the rendered icon.


{docstring Gamelib.CuePlan.accepts}

{docstring Gamelib.CuePlan.bound}

# Distinguish a missing chime from a late one
%%%
tag := "dash-check-recharge-sounds"
%%%

Give the chime the same one-tick grace period as the flash.
Check each channel against the return tick so a flash cannot satisfy the sound requirement.
Keep recording through tick 8 to catch a chime one tick past the second deadline.

Continue in the same file.

```lean
def soundRule (tick : Nat) : CueRule Nat String String :=
  { flashRule tick with
    channel := "audio", variants := ["chime"] }

def responses (ticks : List Nat) :
    CuePlan Nat String String :=
  ⟨⟨[("ready",["hud"]),("chime",["audio"])]⟩,
    ticks.flatMap fun t => [flashRule t, soundRule t]⟩

def chime (cause tick : Nat) :
    Timed Nat (Cue Nat String String) :=
  ⟨tick,⟨cause,"audio","chime"⟩⟩

def missingSound := [flash 3 3, chime 3 4, flash 6 6]
def lateSound := missingSound ++ [chime 6 8]

#guard returns.any fun ticks =>
  (responses ticks).accepts 8 (missingSound ++ [chime 6 7])
#guard returns.any fun ticks =>
  (responses ticks).issues 8 missingSound == [.count 3 0]
#guard returns.any fun ticks =>
  (responses ticks).issues 8 lateSound ==
    [.count 3 0, .unexpected 3]

#guard (soundRule 6).timing? (chime 6 7) == some .onTime
#guard (soundRule 6).timings missingSound == []
#guard (soundRule 6).timings lateSound == [(3, .late 1)]
```

Both failures report zero on-time chimes for rule 3, the fourth rule.
In the late trace, event 3 also fails to match any rule.
{name Gamelib.CueRule.timings}`CueRule.timings` keeps the original event index and reports the delay from the deadline.
An empty result means the recording contains no matching cause, channel and asset.
These checks cover the recorded requests. They cannot establish that the player heard the chime.

# Align each chime with its flash
%%%
tag := "dash-align-recharge-sounds"
%%%

At tick 6 the HUD flashes. The chime follows at tick 7.
Both cues meet their deadlines, but the design calls for simultaneous feedback.
Use {name Gamelib.CuePlan.triggerOffsets}`triggerOffsets` to pair the HUD and audio rules for each return.
The signed offset measures the chime tick minus the flash tick.

Continue in the same file.

```lean
def chimeOffsets (plan : CuePlan Nat String String)
    (bounds : Interval Int) :=
  plan.triggerOffsets fun a b =>
    if a == "hud" && b == "audio" then some bounds
    else none

def paired := [flash 3 3, chime 3 3, flash 6 6]
def together := paired ++ [chime 6 6]
def staggered := paired ++ [chime 6 7]

#guard (flashRule 6).lagIssueCount (soundRule 6)
  staggered ⟨0,0,by decide⟩ == 1

#guard returns.any fun ticks =>
  let plan := responses ticks
  let exactLag := chimeOffsets plan ⟨0,0,by decide⟩
  let grace := chimeOffsets plan ⟨0,1,by decide⟩
  plan.acceptsWithOffsets 8 together exactLag &&
    plan.accepts 8 staggered &&
    !plan.acceptsWithOffsets 8 staggered exactLag &&
    plan.offsetIssues staggered exactLag ==
      [.outside 1 ⟨2,3,1⟩] &&
    plan.offsetIssueCounts staggered exactLag == [0,1] &&
    plan.offsetIssueCount staggered exactLag == 1 &&
    plan.offsetIssueCount paired exactLag == 0 &&
    !plan.accepts 8 paired &&
    plan.acceptsWithOffsets 8 staggered grace
```

Offset 1 covers the second return. Events 2 and 3 differ by one tick.
Allowing a lag of zero or one tick lets the chime follow the flash but never precede it.

{name Gamelib.CuePlan.acceptsWithOffsets}`acceptsWithOffsets` checks every matching pair, even when one event matches both rules.
If each event must belong to exactly one rule, use {ref "systems-synchronize-ui-sound-and-effects"}[exclusive cue assignment].

For one pair of rules, {name Gamelib.CueRule.lagIssues}`CueRule.lagIssues` lists violations in recording order,
first by flash and then by chime. It keeps duplicate events and their original indices.
The compiled check skips a flash if both the earliest and latest matching chimes fall within its allowed interval.
For one or two failing flashes it scans the matching chimes directly. For more, it groups adjacent
chimes in balanced trees and checks the earliest and latest tick in each group. This lets it skip a whole
group when all its chimes meet the interval. If every pair fails, the report still needs one entry per pair.

To count violations without building the report, use {name Gamelib.CueRule.lagIssueCount}`CueRule.lagIssueCount`.
It sorts the matching chime ticks once and uses two binary searches per flash.
{name Gamelib.CuePlan.offsetIssueCounts}`CuePlan.offsetIssueCounts` gives one count per offset in input order.
Each invalid offset contributes one issue. Repeated offsets keep separate counts.
{name Gamelib.CuePlan.offsetIssueCount}`CuePlan.offsetIssueCount` sums them.
The recording `paired` has zero timing violations because the second flash has no chime to compare.
The base plan must still pass, as {name Gamelib.CuePlan.acceptsWithOffsets_iff_count}`acceptsWithOffsets_iff_count` requires.

# Find the smallest timing allowance
%%%
tag := "dash-recharge-slack"
%%%

Reverse the order at the second return. The chime now leads the flash by one tick.
Read the first offset failure, then find the smallest allowance that works in both directions.

Continue in the same file.

```lean
def soundFirst :=
  [flash 3 3, chime 3 3, chime 6 6, flash 6 7]

#guard returns.any fun ticks =>
  let plan := responses ticks
  let exactLag := chimeOffsets plan ⟨0,0,by decide⟩
  let after := chimeOffsets plan ⟨0,1,by decide⟩
  plan.firstOffsetIssue? soundFirst exactLag ==
    some (.outside 1 ⟨3,2,-1⟩) &&
    plan.minimumOffsetSlack? 8 soundFirst exactLag ==
      some 1 &&
    plan.acceptsWithOffsets 8 soundFirst
      (exactLag.map (CuePlan.Offset.widen 1)) &&
    !plan.acceptsWithOffsets 8 soundFirst after &&
    plan.minimumOffsetSlack? 8 missingSound exactLag ==
      none
```

The report lists the flash first (event 3) and the chime second (event 2), so the signed offset is −1.
Widening by one tick permits offsets from −1 to 1. Keep the lower bound at zero if the flash must come first or tie.
{name Gamelib.CuePlan.minimumOffsetSlack?}`minimumOffsetSlack?` returns `none` when no symmetric allowance can make the recording pass.
Here, widening the bounds cannot supply the missing second chime.

# Check whether the mixer played both chimes
%%%
tag := "dash-chime-playback"
%%%

Each chime lasts four ticks. The chime at tick 3 still occupies a voice when the second request arrives at tick 6. Protect the first chime and require at least one tick of playback per request.

Continue in the same file.

```lean
abbrev Chime := CuePlayback.Request Nat String String

def clips := CuePlayback.bookings "audio"
  (fun _ => ⟨4,by decide⟩) together

def mixer : VoicePool.Grouped Chime Unit :=
  ⟨⟨1,fun _ _ => none⟩,fun _ => (),fun _ => 2⟩

def chimeFrames (voices : Nat) :=
  (mixer.withCapacity voices).frames
    (VoicePool.prepare () clips)

def missed (frames : List (VoicePool.Frame Chime)) :=
  let out := CuePlayback.shortfalls clips frames
    (fun _ => 1)
  out.toOption.map (List.map fun (v,n) =>
    (v.task.row,v.task.cue.cause,n))

#guard returns.any fun ticks =>
  (responses ticks).accepts 8 together
#guard missed (chimeFrames 1) == some [(3,6,0)]
#guard missed (chimeFrames 2) == some []
#guard missed [] == none
```

{name Gamelib.CuePlayback.bookings}`CuePlayback.bookings` keeps the original row numbers. Row 3 in the mixed HUD and audio trace belongs to the return at tick 6. With one voice it plays for zero ticks.

Pass recorded mixer frames to {name Gamelib.CuePlayback.shortfalls}`CuePlayback.shortfalls` in place of the simulated frames. An empty recording lacks the expected start frames and fails validation. The check covers playback duration. A muted bus can still produce silence.
