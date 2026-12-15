# Audio and channel scheduling

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Modeling guide](Modeling.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Input feedback](#check-feedback-on-accepted-and-rejected-inputs) · [Repeated effects](#count-distinct-pulses-across-layers) · [Clip and mix edits](#merge-clip-and-mix-edits) · [Concurrent sounds](#concurrent-sounds) · [Selection and scheduling](#selection-and-scheduling) · [Routing and reassignment](#routing-and-reassignment)

## Check feedback on accepted and rejected inputs

A player can claim a reward once. The first press should play a chime. A second press should show a notice even though the game rejects the request. The UI in this example omits the notice.

```lean
import Gamelib.Verification.Observation
import Gamelib.Presentation.Feedback
open Gamelib

abbrev Output := Timed Nat (Cue Nat String String)

def reward : Gamelib.System Bool Unit Output where
  initial := false
  step claimed _ :=
    if claimed then none else some ⟨true,[⟨1,0,"audio","chime"⟩]⟩

def feedback (showNotice : Bool) (_ : Bool) (_ : Unit)
    (result : Option (Change Bool Output)) : Option (CueIssue String) :=
  let (channel,asset) := if result.isSome then ("audio","chime") else ("ui","taken")
  let plan : CuePlan Nat String String :=
    ⟨⟨[("chime",["audio"]),("taken",["ui"])]⟩,
      [⟨⟨0,0⟩,channel,[asset],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]⟩
  let trace := match result with
    | some out => out.signals
    | none => if showNotice then [⟨0,0,"ui","taken"⟩] else []
  (plan.issues 2 trace).head?

#guard reward.findInputIssue (feedback false) [()] 1 == .cutoff
#guard reward.findInputIssue (feedback false) [()] 2 == .found [(),()]
#guard reward.firstInputIssue (feedback false) false [(),()] == some (.count 0 0)
#guard reward.findInputIssue (feedback true) [()] 2 == .unreachable
```

The diagnostic receives the prior state, the attempted input and the result of `System.step`. Return `none` when the input meets the rule. A rejected input has no game events, so supply the UI response separately. Each attempt here has its own closed two-tick recording. Use [a complete recording](Systems.md#check-a-complete-feedback-recording) when response windows overlap across inputs.

`firstInputIssue` stops at the first issue or rejection. The search also stops that branch on a rejection, even if the rule accepts the rejection. Use [`System.withFeedback`](#suppress-repeated-warnings-after-a-rejection) to keep processing inputs after a denial.

`findInputIssue_sound` proves that a found sequence is shortest. The limit includes the failing input. A cutoff excludes issues through that limit, and an unreachable result excludes them at every depth for the supplied inputs. An invalid certificate gives no verdict. By `findInputIssue_last`, the prefix before the last input replays successfully and the last attempt produces the reported issue.

## Suppress repeated warnings after a rejection

A player can press Claim again after collecting a reward. Play a warning on the first rejected press and keep subsequent presses quiet.

```lean
import Gamelib.Interaction.Basic
import Gamelib.Verification.Observation
open Gamelib

def reward : Gamelib.System Bool Unit String :=
  ⟨false,fun claimed _ => if claimed then none else some ⟨true,["claim"]⟩⟩

def player (repeatWarning : Bool) := reward.withFeedback false fun warned _ _ result =>
  if result.isSome then ⟨false,["chime"]⟩
  else ⟨true,if warned && !repeatWarning then [] else ["warning"]⟩

def repeated (before : Bool × Bool) (_ : Unit)
    (out : Option (Change (Bool × Bool) (String ⊕ String))) :=
  if before.2 && out.any (fun c => c.signals.contains (.inr "warning"))
  then some "repeated warning" else none

#guard (player true).findInputIssue repeated [()] 3 == .found [(),(),()]
#guard (player false).findInputIssue repeated [()] 3 == .unreachable
#guard ((player false).replay [(),(),()]).any fun out =>
  out.signals == [.inl "claim",.inr "chime",.inr "warning"]
#guard reward.acceptedInputs false [(),(),()] == [()]
```

`System.withFeedback` pairs game state with feedback memory. Its callback receives the previous memory, previous game state, input and optional game result. It returns the next memory and any feedback events. Rejections pass `none` and leave the game state unchanged. Each accepted step emits its game events (`.inl`) before the callback's events (`.inr`).

`withFeedback_run` proves that every input sequence runs to completion. Replay `acceptedInputs` on the original game to obtain the same game state and ordered game events. `withFeedback_reachable` proves that the set of reachable game states stays the same. Search also tracks feedback memory, so an unbounded counter can prevent the search from finishing within the limit. A Boolean flag suffices here.

## Count distinct pulses across layers

A status light should blink twice. Three layers drive the same light. Treat it as on whenever any layer exceeds half gain.

```lean
import Gamelib.Time.Fade
import Gamelib.Time.Runs
open Gamelib

def layers : List (Fade × Window) :=
  [(⟨2,0⟩,⟨0,4,by decide⟩),({},⟨4,6,by decide⟩),({},⟨7,9,by decide⟩)]

def lit := layers.filterMap fun (fade,slot) => fade.above slot (1/2)
#guard Window.onsets lit == [2,7]
#guard (Window.runs lit).map (fun w => (w.start,w.stop)) == [(2,6),(7,9)]
#guard (Window.onsetOverloads lit 5 1).isEmpty
#guard (Window.onsetOverloads lit 6 1).map (fun (w,ss) => (w.start,w.stop,ss)) ==
  [(7,8,[2,7])]
```

The second layer takes over at tick 4 with no dark tick between layers. Tick 6 separates the two pulses. At tick 7 a five-tick window includes ticks 3 through 7. A six-tick window also includes the first start at tick 2, so the limit of one start fails for one tick.

`Window.runs` sorts the input and merges overlapping or touching windows. `Window.onsets` counts a run starting at tick zero. `Window.mem_onsets` characterizes each start by the current and preceding ticks. Pass the full history when a pulse can begin before the period under review.

`Window.onsetOverloads` reports half-open intervals and the start ticks responsible for each violation. A zero-width window contains no starts. `Window.onsetOverloads_iff` relates each report to the count in `Window.recentOnsets`. Group layers by the signal they control. The check uses the supplied on/off intervals and does not simulate blending or measure screen luminance.

### Count pulses after alpha blending

Use `LightLayer` when overlapping layers change the brightness at the same point. Supply relative luminance in linear light and opacity between zero and one. Draw from back to front over an opaque scene. A layer's fade multiplies its opacity.

```lean
import Gamelib.Interaction.LightLayer
open Gamelib

def glow : LightLayer :=
  {slot := ⟨1,8,by decide⟩, shade := 1, opacity := 1/2, fade := ⟨2,0⟩}
def halo : LightLayer :=
  {slot := ⟨3,10,by decide⟩, shade := 1, opacity := 1/2}
def mask : LightLayer := {slot := ⟨4,6,by decide⟩, shade := 0}
def layers := [glow,halo,mask]
def view : Window := ⟨0,11,by decide⟩

#guard LightLayer.composite layers 0 2 == 1/4
#guard LightLayer.composite layers 0 3 == 3/4
#guard LightLayer.composite layers 0 4 == 0
#guard LightLayer.composite [mask,glow,halo] 0 4 == 3/4

def bright := LightLayer.above layers 0 (1/2) view
#guard bright.map (fun w => (w.start,w.stop)) == [(3,4),(6,8)]
#guard Window.onsets bright == [3,6]
```

Neither white layer alone exceeds half brightness on black. Together they reach three quarters. The opaque mask hides both at ticks 4 and 5. Moving it behind them leaves one continuous pulse.

`LightLayer.above_iff` proves that the returned runs contain exactly the observed ticks strictly above the cap. The result clips runs at the observation boundaries. To distinguish a new pulse from one already in progress, include the previous tick before counting starts and discard starts before the period of interest.

`LightLayer.bounds` encloses the samples in a window. The search splits windows whose bounds straddle the cap. In the worst case it can inspect every tick. This model assumes uniform layers at a single point and linear source-over blending. Supply the scene luminance in the range [0,1]. The model omits tone mapping, additive effects and spatial filtering.

## Merge clip and mix edits

A sound designer replaces the chime while a mixer changes its bus and gain. Each field accepts a one-sided change or two identical edits. Two different replacements for the same clip cause a conflict.

```lean
import Gamelib.Presentation.Merge
open Gamelib

abbrev Cue := Audio String String Nat
def chime : Cue := ⟨"bell","effects",80⟩
def replacement : Cue := ⟨"glass","effects",80⟩
def mix : Cue := ⟨"bell","ui",60⟩
#guard chime.mergeFields? replacement mix == some ⟨"glass","ui",60⟩
#guard chime.mergeFields? replacement {mix with clip := "harp"} == none
```

For [mounted audio assets](Assets.md#merge-fields-inside-an-asset), pass `fun _ => Audio.mergeFields?` to `Assembly.mergeChangesWith`. Use mount requirements to check that the chosen clip can play on the resulting bus.

## Concurrent sounds

### Give sound and effects a shared period

A flash must start by tick 1 and fire a third time by tick 9. A chime starts at tick 3 and must wait until after tick 6 to sound again. These deadlines force a four-tick period. The two tracks keep their own start times.

```lean
import Gamelib.Time.Tracks
open Gamelib Gamelib.Cadence

def cues : Tracks String String where
  keys := ["flash","chime"]
  schedule
    | "flash" => {byTick := [⟨"start",0,1⟩,⟨"third",2,9⟩]}
    | _ => {after := [⟨"ready",0,2⟩,⟨"second",1,6⟩],byTick := [⟨"start",0,3⟩]}

#guard (cues.fit (fun _ => 1) 8).any fun timing =>
  let events := timing.events cues.keys ⟨3,11,by decide⟩
  timing.period == 4 && events.map (fun e => (e.atTime,e.event)) ==
    [(3,"chime",0),(5,"flash",1),(7,"chime",1),(9,"flash",2)]

def late : Tracks String String :=
  {cues with schedule := fun k =>
    if k == "chime" then {after := [⟨"second",1,7⟩],byTick := [⟨"start",0,3⟩]}
    else cues.schedule k}

#guard late.conflict == some ("chime","flash")
```

`Tracks.fit` chooses the feasible period nearest the requested value, then the nearest first tick for each listed key. Each [schedule](Controls.md#constrain-a-repeating-event-by-its-deadlines) uses a positive first tick. Use the same unit across tracks. A shared period keeps the time difference between corresponding events constant. It allows clips to overlap. Check their durations separately when channels are limited.

`Timing.events` returns the track and its zero-based occurrence index in chronological order. It includes tick 3 and excludes tick 11. Indices count from the start of the track, even for a window late in playback. The first appearance of each key determines tie order. Duplicate keys produce no extra events.

In `late`, the chime needs a period of at least five ticks, while the flash allows at most four. `Tracks.conflict` identifies two incompatible tracks. A track that cannot satisfy its own deadlines can appear twice.

### Count channels for repeating clips across a window

A bell starts at tick 1 and repeats every four ticks. Each ring lasts six ticks. At tick 6 the first two rings are still playing. Counting starts inside the playback window would miss both.

```lean
import Gamelib.Time.TrackBookings
open Gamelib Gamelib.Cadence

def timing : Timing String := ⟨4,fun k => if k == "bell" then 1 else 3,by decide⟩
def keys := ["bell","flash","tap"]
def bus (k : String) := if k == "flash" then "visual" else "audio"
def duration (k : String) := if k == "bell" then 6 else 2
def clips := timing.bookings keys bus duration ⟨6,10,by decide⟩

#guard timing.demand keys bus duration "audio" 6 == 2
#guard Capacity.activeAt "audio" clips 6 == [("bell",0),("bell",1)]
#guard Capacity.activeAt "audio" clips 7 == [("bell",1),("tap",1)]
#guard (Booking.channels "audio" clips).length == 2
#guard (Booking.channels "visual" clips).length == 1
```

`Timing.bookings` clips each occurrence to the window, including the start tick and excluding the stop tick. The task keeps its track key and original occurrence index. A zero duration produces no booking. A clip ending at the window start leaves the channel free. For a fixed channel assignment across several windows, pack their combined interval once. Separate calls can assign the same occurrence to different channels.

Use `Timing.demand` for a single tick. It counts concurrent occurrences directly from the first tick, period and duration of each distinct track. It skips elapsed cycles even when a long clip overlaps many later starts. `Timing.channels_iff` proves that the minimum channel count fits a budget exactly when demand stays within budget throughout the window. This assumes one interchangeable channel per active occurrence on the selected bus.

### Size a bus for indefinite playback

A bell rings every four ticks, starting at tick 1. Each ring lasts ten ticks. A two-channel bus handles the first two rings. At tick 9 the third ring starts before the first one ends.

```lean
import Gamelib.Time.TrackPeak
open Gamelib Gamelib.Cadence

def loopTiming : Timing String := ⟨4,fun _ => 1,by decide⟩
def bus (_ : String) := "effects"
def duration (_ : String) := 10

#guard loopTiming.peakDemand ["bell"] bus duration "effects" == 3
#guard loopTiming.firstDemand ["bell"] bus duration "effects" 3 == some 9
#guard loopTiming.firstDemand ["bell"] bus duration "effects" 4 == none
```

`peakDemand` gives the minimum number of interchangeable channels that suffices for every finite playback window. `peakDemand_le_iff` proves this for all windows, including those that begin during a clip. The tracks share a positive period, have fixed durations and keep repeating. Each active occurrence uses one channel on its bus.

Pass the budget plus one to `firstDemand` to find the first overload. It returns `none` if the demand never reaches that threshold. Passing zero returns tick zero, even on an empty bus. `peakTick` gives one witness to the peak. Pass the result of `peakDemand` to `firstDemand` for the earliest such tick.

Demand can increase only at a clip start. At a fixed position within each period, demand never decreases across successive cycles. Once the first clip of each track has ended, the count at that position repeats. The peak calculation checks the distinct start positions and tick zero. The earliest-hit search uses binary search over cycle numbers at each position. Neither operation enumerates all ticks or builds a list of overlapping clips.

### Combine tracks with different periods

A bell rings every four ticks starting at tick 1. A tap sounds every six ticks starting at tick 3. Both clips last one tick. Each needs one channel, and the first overlap occurs at tick 9.

```lean
import Gamelib.Time.TrackPeak
open Gamelib Gamelib.Cadence

def rhythm (key : String) : Cycle :=
  if key == "bell" then ⟨1,4,by decide⟩ else ⟨3,6,by decide⟩
def keys := ["bell","tap"]
def bus (_ : String) := "effects"
def duration (_ : String) := 1
def mix := Mix.onBus keys rhythm bus duration "effects"

#guard mix.period == 12 && mix.startCount == 5
#guard mix.peakDemand == 2
#guard mix.firstDemand 2 == some 9
#guard mix.firstDemand 3 == none

def clips := Cadence.bookings rhythm keys bus duration ⟨8,11,by decide⟩
#guard Capacity.activeAt "effects" clips 9 == [("bell",2),("tap",1)]
```

`Mix.onBus` counts each key once and drops other buses and zero-duration clips. It computes the least common multiple of the remaining periods. `Mix.peakDemand_le_iff` proves that a channel budget covers the peak exactly when it covers every finite playback window.

Check `mix.startCount` before searching a long common period. It counts starts before merging simultaneous events. Here three bell starts and two tap starts give five. The phase search checks at most `startCount + 2` candidate ticks for the peak. For a single tick, `mix.demand t` counts active clips directly. For a short interval, `Cadence.bookings` skips earlier clips that have already ended.

### Find the first simultaneous start

Use `Cycle.intersect` for two repeating events or `Cycle.common` for a list. The result is a cycle whose first tick is the earliest simultaneous start and whose period is the least common multiple. The first two cycles below meet at tick 9 and every 12 ticks after that. Adding a third cycle shifts the first coincidence to tick 45.

```lean
import Gamelib.Time.CycleIntersection
open Gamelib

def bell : Cycle := ⟨1,4,by decide⟩
def tap : Cycle := ⟨3,6,by decide⟩

#guard (bell.intersect tap).any fun c => c.first == 9 && c.period == 12
#guard (Cycle.common [bell,tap,⟨0,5,by decide⟩]).any fun c =>
  c.first == 45 && c.period == 60
#guard (Cycle.common [bell,tap,⟨0,2,by decide⟩]).isNone
```

Two cycles can meet when the difference between their first ticks is divisible by the greatest common divisor of the periods. The calculation uses the extended Euclidean algorithm and respects both first ticks. `Cycle.common_spec` proves that the result covers exactly the ticks shared by every input. An empty list allows every tick starting at zero.

`Mix.upperBound` sums the individual track peaks. Each track reaches its peak once enough copies overlap, then reaches it again at every subsequent start. When these starts coincide, `Mix.peakDemand` uses the combined peak directly. `Mix.peakTick` can return this coincidence as its witness. For clips lasting several ticks, the combined peak can occur between starts. If the starts never coincide, the clips can still share a peak while playing.

`Mix.firstDemand` handles the first active clip and thresholds above the upper bound directly. If all clips last one tick, reaching the upper bound requires a simultaneous start. That query also avoids phase enumeration. For other thresholds, the search compares the cost of checking partial overlaps with the number of starts in a common period.

### Align a scene change with musical beats

A bell and a tap start together at ticks 9, 21 and 33. A scene change can start at tick 9, but the cue closes at tick 10. With one tick of possible delay, tick 21 is the first shared beat that leaves enough time.

```lean
import Gamelib.Time.Transition
open Gamelib

def bell : Cycle := ⟨1,4,by decide⟩
def tap : Cycle := ⟨3,6,by decide⟩
def cue := TransitionRule.during [⟨5,10,by decide⟩,⟨20,24,by decide⟩]

#guard cue.earliestOn? bell 1 30 == some 5
#guard cue.earliestAligned? [bell,tap] 1 30 == some 9
#guard (cue.tolerate 1).earliestAligned? [bell,tap] 1 30 == some 21
#guard (cue.tolerate 1).earliestAligned? [bell,tap] 1 20 == none
#guard (cue.onCycle bell).earliest? 0 7 == some 1
```

`earliestOn?` and `earliestAligned?` accept inclusive tick bounds and return an absolute tick. They align the request with a beat. The actual cut may occur later if the game delays it. Combine the cue with [loading budgets](Transitions.md#find-a-cut-that-fits-graphics-audio-and-cue-timing) before applying `tolerate` to require every possible cut to fit.

`onCycle` converts a tick rule to a rule on zero-based occurrence indices. In the example, bell occurrence 1 lands at tick 5. Apply `tolerate` before `onCycle` to measure delay in ticks, or after it to measure delay in occurrences.

`earliestAligned_spec` proves that the chosen tick is the first passing occurrence of every cycle in the range. Incompatible cycles give `none`. An empty list permits every tick. The search uses `Cycle.common` and maps changes in the rule to occurrence indices without enumerating every beat.

### Start preparation before a beat

A scene can start preparing during ticks 2 through 4. The music tracks meet at tick 9, when the screen can change. With exactly five ticks of preparation, issue the request at tick 4. If the transition can take five to seven ticks, the request can start at tick 2.

```lean
import Gamelib.Time.Transition
open Gamelib

def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]

#guard request.plan? cut ⟨5,5,by decide⟩ beats 8 11 == some ⟨4,9⟩
#guard request.plan? cut ⟨5,7,by decide⟩ beats 8 11 == some ⟨2,9⟩
#guard request.plan? cut ⟨1,4,by decide⟩ beats 8 11 == none
```

`plan?` returns the request tick followed by the actual cut tick. Its inclusive search bounds and all cycles constrain the cut. The request can precede the lower bound. Use a request rule to specify when preparation may start. The lead interval includes both endpoints. An empty cycle list removes beat alignment.

`withLead` converts a request rule into a rule on possible cuts. Use `requestFor?` to recover the earliest request for a chosen cut. `plan_spec` proves that the result minimizes the cut tick, then the request tick, and that `none` excludes every valid pair.

The scheduler chooses a duration within the lead interval. If the preparation time varies, the game can hold the result for a beat or [check the full delay range](Transitions.md#allow-for-a-delayed-scene-change) when the cut must happen immediately upon completion.

### Hold a prepared scene until the beat

Preparation takes two to four ticks. The game can start it at ticks 2, 3 or 4. To hit the shared beat at tick 9, start at tick 4 and allow up to three ticks of waiting. The fastest preparation finishes at tick 6 and waits three ticks. The slowest finishes at tick 8 and waits one.

```lean
import Gamelib.Time.Transition
open Gamelib

def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩

#guard request.bufferedPlan? cut duration beats 8 11 2 == none
#guard request.bufferedPlan? cut duration beats 8 11 4 == some ⟨3,9⟩
#guard request.minimumHold? cut duration beats 8 11 == some (3,⟨4,9⟩)
#guard (List.range' 2 3).map (TransitionRule.Plan.mk 4 9).waitAfter == [3,2,1]
```

`bufferedPlan?` takes a maximum wait in ticks. It chooses the earliest feasible cut and then the earliest request. `minimumHold?` minimizes the waiting allowance first and uses the same tie order. Both methods require a single plan that works for every preparation duration in the closed interval. Use [storage rules](Transitions.md#reserve-memory-while-waiting-for-a-beat) to check memory during the wait. To limit clip starts and graphics memory together, [combine the audio and graphics rules](Transitions.md#schedule-a-cut-under-audio-and-memory-limits).

`buffered_iff` proves that checking the latest completion and the longest wait covers all possible durations. `Buffered.waitAfter` proves the wait reaches the target tick within the allowance. `minimumHold_exact` proves the shortest preparation uses the entire minimum allowance. These guarantees assume the game can trigger the cut at the chosen tick after preparation finishes.

### Find the first overlap of recurring windows

A light stays on for two ticks every four ticks, starting at tick 0. A chime lasts two ticks every six ticks, starting at tick 1. Their start times never coincide. Both are active at tick 1.

```lean
import Gamelib.Time.TrackPeak
open Gamelib Gamelib.Cadence

def light : Cycle.Pulse := ⟨⟨0,4,by decide⟩,2⟩
def chime : Cycle.Pulse := ⟨⟨1,6,by decide⟩,2⟩
#guard (light.cycle.intersect chime.cycle).isNone
#guard Cycle.Pulse.firstCommon [light,chime] == some 1

def clips (key : Bool) := if key then light else chime
def mix := Mix.onBus [true,false] (fun k => (clips k).cycle)
  (fun _ => ()) (fun k => (clips k).width) ()

#guard mix.alignedStarts.isNone
#guard mix.firstDemand mix.upperBound == some 1
```

Each pulse covers its start and excludes its end. A zero width never activates. A width at least as long as the period keeps the pulse active from its first tick onward. An empty list accepts tick zero. `Pulse.firstCommon_spec` proves that the reported tick is the first overlap and that `none` rules out any overlap.

For a clip lasting ten ticks on a four-tick cycle, three copies overlap for two ticks after the third start and after each later start. `Cycle.peakPulse` describes those two-tick windows. `Mix.peakPulses_iff` proves that all tracks reach their individual peaks together exactly when the combined demand reaches `Mix.upperBound`.

`Cycle.Pulse.combinations` multiplies the number of active offsets per pulse, counting uninterrupted coverage as one offset. The product can grow quickly. For the upper bound, `Mix.firstDemand` uses the window calculation when the product is at most `mix.startCount`. Otherwise it searches the start phases. If no common peak exists, the next step checks which tracks can peak together.

### Size a bus when only some tracks can peak together

Two clips start on opposite tick parities and repeat every six and ten ticks. Each lasts three periods plus one tick. Once playback builds up, each track keeps three copies active. The fourth copy lasts one tick on each start. Those extra copies can never coincide, so seven channels suffice.

```lean
import Gamelib.Time.TrackPeak
open Gamelib Gamelib.Cadence

def rhythm (k : Bool) : Cycle :=
  if k then ⟨0,6,by decide⟩ else ⟨1,10,by decide⟩
def mix := Mix.onBus [true,false] rhythm (fun _ => ())
  (fun k => 3 * (rhythm k).period + 1) ()

#guard mix.upperBound == 8 && mix.peakDemand == 7
#guard mix.firstDemand 7 == some 24
#guard mix.firstDemand 8 == none
#guard mix.overlapCount == 4 && mix.startCount == 8
```

`Mix.overlapCount` bounds the number of combinations to check when any subset of tracks can peak. Each track contributes one choice for its baseline plus one for each possible peak offset. The count can grow exponentially with the number of tracks. When it exceeds `startCount`, the fallback uses start phases instead. Both methods include the buildup before the first clip ends.

For recurring UI or effect windows, `Cycle.Pulse.concurrent` counts how many windows are active at a tick. It counts each window once, even when its own repetitions overlap. `Cycle.Pulse.overlaps` returns cycles paired with guaranteed counts. At each tick the largest count among the cycles firing then equals the actual count, as proved by `overlaps_spec`. Different pairs can describe the same tick, so adding their counts would overstate demand.

### Limit overlapping sounds and effects

Three sounds play on a bus with two voices. At tick 4 the bus needs an extra voice. Two sounds end at tick 5.

```lean
import Gamelib.Time.Capacity
open Gamelib

def bus : Capacity Nat := { limit := 2 }
def sounds : List (Booking Unit Nat) :=
  [⟨(),8,⟨0,5,by decide⟩⟩,⟨(),4,⟨3,10,by decide⟩⟩,⟨(),3,⟨4,5,by decide⟩⟩]
#guard bus.profile () sounds == [(0,1),(3,2),(4,3),(5,1),(10,0)]
#guard bus.peak () sounds == 3
#guard bus.peakTime () sounds == 4
#guard bus.overloads () sounds == [4]
#guard (bus.overloadSpans () sounds).map (fun w => (w.start,w.stop)) == [(4,5)]
#guard (bus.overloadWindows () sounds).map (fun (w,ids) => (w.start,w.stop,ids)) ==
  [(4,5,[8,4,3])]
#guard bus.select (Capacity.activeAt () sounds 4) [ascending id] == [3,4]
```

Use one owner per resource pool. Each task costs one unit unless you supply a cost function. `peak` gives the smallest limit that covers every tick. `peak_spec` proves that `peakTime` returns the first tick with that load, including tick zero when all loads are zero. The search checks booking boundaries, so a long silence adds no work.

Use `profile` for a timeline of (tick, load) pairs. The sweep sorts starts and stops, then records one sample after all changes at each boundary. `mem_profile` and `profile_order` prove that each boundary appears once, in increasing order, with the same load as `loadAt`.

Use `overloads` for start ticks or `overloadSpans` for half-open windows. Each window includes its start and excludes its stop. `overloadSpans_iff` proves that the windows cover exactly the ticks where demand exceeds capacity. A boundary splits a window even when one task replaces another at the same cost.

Request `overloadWindows` when you also need the active tasks in booking order, including duplicates. This report can grow quadratically if many tasks stay active across many boundaries. Use `overloadSpans` to avoid building those lists.

`overloadWindows_iff` proves that the report covers exactly the ticks above the limit and lists the tasks active at each tick. `overloadWindows_unique` rules out distinct windows covering the same tick. `peak_le_iff` connects the budget check to an empty list of overloads.

Use `select` at each scheduling decision. Equal ranks retain input order. Tasks that exceed the remaining budget leave room for later tasks. The caller decides whether a skipped effect can resume. Use `Timeline.debounce` before booking if repeated triggers should merge.

### Duck music during playback

Use one request list per target mix. Give each source a positive reduction in decibels and set attack and release in playback ticks. At each tick, subtract the largest current reduction from the target level in dB. Each request has its own ramp, so overlapping requests never add their depths.

```lean
import Gamelib.Time.Ducking
open Gamelib

def pool : VoicePool Nat := ⟨1,id⟩
def clips : List (Booking Nat Nat) :=
  [⟨0,1,⟨0,10,by decide⟩⟩,⟨0,2,⟨3,9,by decide⟩⟩]

def requests := pool.ducks 0 clips fun v =>
  if v.task == 1 then some {depth := 4, attack := 9, release := 2} else none

#guard (List.range 6).map (Duck.attenuation requests) == [0,2,4,4,2,0]
#guard Duck.firstGap requests ⟨2,6,by decide⟩ 3 == some 4

def fixed := requests.filterMap Duck.Request.fixedAttack
#guard (List.range 6).map (Duck.attenuation fixed) == [0,4/9,8/9,8/9,4/9,0]
#guard Duck.firstGap fixed ⟨2,6,by decide⟩ 3 == some 2

#guard Duck.firstExcess requests ⟨4,8,by decide⟩ 0 == some 4
#guard Duck.firstExcess requests ⟨4,8,by decide⟩ 2 == none
#guard Duck.firstExcess requests ⟨5,8,by decide⟩ 0 == none
```

The default ramp uses the known playback length. Clip 2 takes the only voice at tick 3. Clip 1 reaches 4 dB on its last audible tick, tick 2, because the attack shortens to fit playback. Release starts at full depth on tick 3 and ends at zero on tick 5. A zero release drops to zero at the cut. Rejected clips and clips whose rule returns `none` produce no request.

Use `fixedAttack` to model interruptions that the mixer cannot predict. The attack still takes 9 ticks to reach 4 dB, so playback ends with only 8/9 dB of attenuation. Release starts from that value. A one-tick clip with a nonzero attack never lowers the mix and produces no request. `Request.fixedAttack_active` proves that during playback the reduction depends only on the original rule and elapsed time. `Request.fixedAttack_stable` guarantees that repeating the conversion preserves the result.

`Duck.firstGap` merges the intervals that meet the threshold without visiting every tick. It returns the first tick below the threshold or `none` if the entire window passes. Nonpositive thresholds always pass. `Duck.firstGap_spec` proves both outcomes.

To check recovery, pass the deadline and the end of the monitoring period as a window to `Duck.firstExcess`. At tick 4 the mix still carries 2 dB of attenuation. A cap of 2 dB passes, but a requirement to restore the original level fails until tick 5. The check includes new triggers anywhere in the window. A negative cap fails at the start even with no requests. `Duck.firstExcess_spec` proves that the result is the earliest violation or that the whole window passes.

Use [the caption coverage check](Text.md#check-captions-across-ducking-intervals) when a bus reduction changes which ticks require subtitles.

### Simulate voice stealing on an audio bus

A warning interrupts a long ambient sound on a bus with one voice. A second ambient request arrives while the warning plays. The bus falls silent when the warning ends because neither ambient request resumes.

```lean
import Gamelib.Time.Voices
open Gamelib

def bus : VoicePool String :=
  ⟨1,fun clip => if clip == "warning" then 10 else 1⟩

def sounds : List (Booking String String) := [
  ⟨"effects","wind",⟨0,10,by decide⟩⟩,
  ⟨"effects","warning",⟨3,5,by decide⟩⟩,
  ⟨"effects","wind",⟨4,8,by decide⟩⟩]

#guard VoicePool.required "effects" sounds == 3
#guard (bus.firstLoss "effects" sounds).map (·.tick) == some 3
#guard bus.capacity.peakTime "effects" sounds == 4

def schedule := VoicePool.prepare "effects" sounds
#guard (schedule.firstLoss {bus with limit := 2}).map (·.tick) == some 4
#guard (schedule.firstLoss {bus with limit := 3}).isNone

def trace := schedule.frames bus
#guard trace.map (·.tick) == [0,3,4]
#guard trace.map (fun f => f.interrupted.map (·.index)) == [[],[0],[]]
#guard trace.map (fun f => f.rejected.map (·.index)) == [[],[],[2]]
#guard (VoicePool.snapshot trace 4).map (·.task) == ["warning"]
#guard (VoicePool.snapshot trace 5).isEmpty
#guard (bus.durations "effects" sounds).map (fun (v,n) => (v.index,n)) ==
  [(0,3),(1,2),(2,0)]
```

Use `VoicePool.required` to size the bus before choosing priorities. All three original windows overlap at tick 4, so preserving every sound takes three voices. `required_iff` proves that this minimum works for any priority function.

Use `bus.firstLoss` to inspect the earliest interruption or rejection without processing later batches. Here the first loss happens at tick 3, before peak demand. `firstLoss_spec` proves that the original demand first exceeds the limit at this tick. Later demand still counts interrupted clips until their scheduled stops, so a later overload need not cause another loss.

Use `VoicePool.prepare` once when testing several limits or priority functions on the same bus. It indexes bookings by start tick and preserves input order within each batch. `schedule.frames bus` returns the same trace as `bus.frames "effects" sounds`. The theorem `prepared_firstLoss` proves that both ways of finding the first loss agree.

Each booking takes one voice. `VoicePool.frames` groups starts on the selected bus by tick. It releases expired voices before ranking the remaining voices and new requests together. Higher scores win. Equal scores preserve the incumbent first, then the earlier input occurrence. Indices start at zero in the original booking list across all buses.

Each frame lists the voices still playing after the decision. `started` selects new admissions. `lost` combines interrupted voices and rejected arrivals. Natural endings never appear in `lost`. Reuse a trace with `snapshot` for repeated queries, including ticks without a frame. `playingAt` builds the trace for a single query.

Use `durations` to check how much of each sound plays. The first wind plays for three ticks, the warning plays for two and the rejected wind plays for zero. The result follows booking order on the selected bus. `duration_iff` proves that an occurrence with duration `n` appears in `playingAt` exactly from its scheduled start up to, but excluding, `start + n`. The calculation visits start batches and indexes losses by booking number, so it does not need to sample every tick.

`frames_valid` proves that every arrival appears once, a loss requires a full pool, and no lost voice outranks a survivor. `no_resumption` excludes lost occurrences from all later frames. A new booking of the same clip can play again. The model assumes fixed priority and immediate cuts. It does not model fades or virtual playback.

#### Guarantee a minimum playback time

A wind loop starts at tick 0. A higher-priority warning arrives at tick 3 and lasts two ticks. A second wind request arrives at tick 4. Keeping every clip requires three voices, but one voice can play the first two ticks of wind and the entire warning.

```lean
import Gamelib.Time.Voices
open Gamelib

def sounds : List (Booking Unit String) := [
  ⟨(),"wind",⟨0,10,by decide⟩⟩,
  ⟨(),"warning",⟨3,5,by decide⟩⟩,
  ⟨(),"wind",⟨4,8,by decide⟩⟩]

def priority (clip : String) := if clip == "warning" then 10 else 1

def need (v : VoicePool.Voice String) :=
  if v.task == "warning" then v.slot.stop - v.slot.start
  else if v.index == 0 then 2 else 0

#guard VoicePool.required () sounds == 3
#guard match VoicePool.minimumFor () sounds need priority with
  | .ok n => n == 1
  | .error _ => false

def bus : VoicePool String := ⟨1,priority⟩
#guard (bus.shortfalls () sounds need).isEmpty
#guard (bus.shortfalls () sounds (fun _ => 1)).map (fun (v,n) => (v.index,n)) == [(2,0)]
```

The minimum counts consecutive ticks from the scheduled start. Zero allows a request to be rejected. All requests still compete for voices until their scheduled end or interruption. A minimum changes the check without changing playback.

`shortfalls` returns the missed occurrences and their actual durations in booking order. `shortfalls_empty_iff` connects an empty report to playback at every required tick. `minimumFor_spec` proves the smallest passing pool size for the supplied priorities. An `.error` identifies a request whose minimum exceeds its entire booking, which no pool size can fix.

The search reuses the start batches while testing sizes below peak demand. If every clip must finish, the answer follows directly from peak demand.

#### Choose priorities for a fixed voice limit

The effects bus has one voice. Keeping the wind playing costs two missed warning ticks and four missed ticks of the second wind. Interrupting the wind for the warning costs seven ticks of the first wind and four of the second. The interruption becomes cheaper when each missed warning tick costs six points.

```lean
import Gamelib.Time.Voices
open Gamelib

def sounds : List (Booking Unit String) := [
  ⟨(),"wind",⟨0,10,by decide⟩⟩,
  ⟨(),"warning",⟨3,5,by decide⟩⟩,
  ⟨(),"wind",⟨4,8,by decide⟩⟩]

def need (v : VoicePool.Voice String) := v.slot.stop - v.slot.start
def weight (warningCost : Nat) (v : VoicePool.Voice String) :=
  if v.task == "warning" then warningCost else 1
def priority (favored clip : String) := if clip == favored then 1 else 0
def choose (warningCost : Nat) :=
  VoicePool.bestPriority () sounds need (weight warningCost) 1 ["wind","warning"] priority

#guard choose 1 == some ("wind",6)
#guard choose 6 == some ("warning",11)
def winner : VoicePool String := ⟨1,priority "warning"⟩
#guard winner.shortfallCost () sounds need (weight 6) == 11
#guard (winner.shortfalls () sounds need).map (fun (v,n) => (v.index,n)) == [(0,3),(2,0)]
```

`shortfallCost` charges each occurrence for the ticks missing from its requested minimum. Extra playback earns no credit. A zero weight waives the charge while the sound still competes for a voice. With positive weights, `shortfallCost_zero_iff` proves that a zero score means every occurrence meets its minimum and conversely.

`bestPriority` groups starts once and simulates each supplied policy. It returns the first policy with the lowest cost and its score, or `none` for an empty candidate list. `bestPriority_spec` proves optimality for this bus, booking list, voice limit and set of candidates. An impossible minimum still incurs a charge. Use `minimumFor` to check whether the requested durations are possible.

#### Share one priority policy across scenes

A short notification and a longer voice line start together on a bus with one voice. In the lobby, missing the notification costs one point and losing the line costs three. The tutorial requires the notification to play. Its minimum rules out the cheaper lobby policy.

```lean
import Gamelib.Time.VoicePlan
open Gamelib Gamelib.VoicePool

def lobby : Scenario Unit String where
  bus := ()
  bookings := [⟨(),"notice",⟨0,1,by decide⟩⟩,⟨(),"line",⟨0,3,by decide⟩⟩]
  limit := 1
  frequency := 4

def tutorial : Scenario Unit String :=
  { lobby with
    frequency := 1
    minimum := fun v => if v.task == "notice" then 1 else 0 }

def choose (scenes : List (Scenario Unit String)) :=
  bestAcross scenes ["line","notice"] fun favored clip => if clip == favored then 1 else 0

#guard choose [lobby] == some ("line",4)
#guard choose [lobby,tutorial] == some ("notice",15)
#guard choose [lobby,{tutorial with minimum := fun _ => 1}] == none
```

Each `Scenario` simulates its own bookings from silence. Use separate limits for different devices or buses. A policy must meet every `minimum`, even in scenes with zero frequency. For passing policies, multiply each scene's `shortfallCost` by its `frequency` and sum the results. By default the minimum is zero, the target is the full booking and both weight and frequency are one.

`bestAcross_spec` proves that the winning policy meets every minimum and minimizes this total among the supplied candidates. Ties favor the first candidate. An empty scene list gives every candidate a score of zero. The result is `none` if no candidate passes, including when the candidate list is empty.

For repeated comparisons, `scene.prepareScore` returns a function from priorities to an optional score. A failed minimum yields `none`. Use `VoicePool.prepareDurations` to reuse the same booking index when comparing actual playback times across pools.

#### Carry playback across scene transitions

A music cue starts at tick 1 in a three-tick intro. A line of dialogue starts when the next scene opens at tick 3. The music can continue until tick 9. With one voice, equal priorities leave the music playing and reject the line. A policy that favors speech plays the full line and cuts the music after two ticks.

```lean
import Gamelib.Time.Segments
import Gamelib.Time.VoicePlan
open Gamelib Gamelib.Booking Gamelib.VoicePool

def introScene : Segment Unit String where
  duration := 3
  bookings := [⟨(),"music",⟨1,9,by decide⟩⟩]
  carry := fun b => b.task == "music"

def conversation : Segment Unit String where
  duration := 2
  bookings := [⟨(),"speech",⟨0,2,by decide⟩⟩]

def rank (favorSpeech : Bool) (clip : String) :=
  if favorSpeech && clip == "speech" then 1 else 0

#guard match Segment.compile [introScene,conversation] with
  | .error _ => false
  | .ok bs =>
    let run : Scenario Unit String := {
      bus := (), bookings := bs, limit := 1
      minimum := fun v => if v.task == "speech" then 2 else 0 }
    bestAcross [run] [false,true] rank == some (true,6)
```

`Booking.Segment.compile` adds each segment's duration to the next start time. A booking ends at the segment boundary if it would overrun and `carry` is false. A carried booking keeps its original duration even past the final segment. It still competes for a voice and can be interrupted. Use one pool limit and priority policy for the entire run on each bus.

A booking must start before the end of its own segment. A start at the boundary belongs at tick zero of the next segment. The first invalid start returns a `StartError` with zero-based segment and local booking indices, local start and duration. The optional offsets for time and segment numbering both default to zero.

`compile_iff` characterizes successful compilation. `compile_length` and `compile_at` prove that every booking keeps its position in concatenated input order, including bookings on other buses. `place_active` relates global playback windows to local ticks and the exit rule.

#### Crossfade two clips

The outgoing track runs from tick 1 to tick 8. The next track starts at tick 4 and ends at tick 10. The four-tick overlap sets the length of both ramps. To schedule this across a scene boundary at tick 4, mark the outgoing track for carry and start the incoming track at local tick zero.

```lean
import Gamelib.Time.Fade
open Gamelib

def first : Window := ⟨1,8,by decide⟩
def second : Window := ⟨4,10,by decide⟩
def tracks : List (Booking Unit String) := [⟨(),"intro",first⟩,⟨(),"loop",second⟩]

def levels (limit tick : Nat) : List (String × Rat) :=
  match Fade.crossfade first second with
  | none => []
  | some (outgoing,incoming) =>
    let pool : VoicePool String := ⟨limit,fun t => if t == "loop" then 1 else 0⟩
    let fade := fun (v : VoicePool.Voice String) =>
      if v.index == 0 then outgoing else incoming
    (VoicePool.gains (pool.frames () tracks) fade tick).map fun (v,g) => (v.task,g)

#guard levels 2 5 == [("loop",1/4),("intro",3/4)]
#guard levels 2 8 == [("loop",1)]
#guard levels 1 4 == [("loop",0)]
#guard ((Fade.mk 4 0).above second (1/2)).map (fun w => (w.start,w.stop)) == some (7,10)
```

`Fade.crossfade` requires the second window to start during the first window or at its end and finish at or after the first end. Adjacent windows switch immediately. A gap or reversed endpoints yield `none`. During the overlap, `crossfade_gains` gives the exact linear fractions and `crossfade_sum` proves that the scheduled gains sum to one. This describes gain coefficients. Perceived loudness depends on the signals.

`VoicePool.gains` samples the surviving voices in snapshot order. A voice at zero gain still occupies a channel. With one voice the higher-priority loop interrupts the intro at tick 4 and starts at zero gain. Playback minimums measure time occupying a voice, including silent ticks.

For an individual sound or visual effect, sample `Fade.gain` with independent `rise` and `fall` durations in ticks. Each duration defaults to zero and is capped at the window length. Overlapping ramps use the smaller value, so a short clip can stay below full gain. Outside the half-open window the gain is zero.

`Fade.above` returns the window where scheduled gain strictly exceeds a cap, or `none` if no tick qualifies. The incoming clip reaches half gain at tick 6 and exceeds it at tick 7. The result stays within the scheduled window even for a negative cap. If playback ends early, restrict the result to the ticks actually played.

#### Find the peak combined gain

A steady loop plays under a cue that rises for four ticks and falls for six. The cue lasts only eight ticks, so the ramps overlap. The combined gain peaks at tick 5, between the start and end of both clips.

```lean
import Gamelib.Time.GainMix
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"loop",⟨0,12,by decide⟩⟩, ⟨(),"cue",⟨2,10,by decide⟩⟩]
def pool : VoicePool String := ⟨2,fun _ => 0⟩
def ds := pool.durations () clips
def curve (v : Voice String) : Fade := if v.task == "cue" then ⟨4,6⟩ else {}
def query : Window := ⟨0,12,by decide⟩

#guard GainMix.peakTick ds curve (fun _ => 1) query == 5
#guard GainMix.peak ds curve (fun _ => 1) query == 7/4
#guard GainMix.peak ds curve (fun _ => 1/2) query == 7/8
```

Pass the durations from either voice policy. Each occurrence contributes its linear fade gain times its constant volume until playback ends. A cut stops the contribution immediately. Nonpositive volumes contribute zero. This sum measures a gain budget. Actual sample peaks depend on the source waveforms, phase and mixer processing. The calculation omits time-varying ducking.

`GainMix.total_trace` relates the sum to the voices playing at the sampled tick. `peakTick_spec` proves that the selected tick is the earliest maximum in the half-open query window. `peak_le_iff` proves that checking this peak against a limit covers every tick.

The search splits at starts and actual ends. Between those boundaries the sum has nonincreasing increments, so binary search locates the first maximum. Each sample visits the supplied voices. Restrict the input to the buses and occurrences of interest for large schedules.

### Fit a mix to a gain limit

The design allows a combined linear gain of 5/4. At tick 3 the mix equals the limit. It first exceeds the limit at tick 4 and peaks at tick 5. Reduce both volumes by the same factor to keep their ratio.

```lean
import Gamelib.Time.GainMix
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"loop",⟨0,12,by decide⟩⟩, ⟨(),"cue",⟨2,10,by decide⟩⟩]
def ds := (VoicePool.mk 2 (fun _ => 0)).durations () clips
def fade (v : Voice String) : Fade := if v.task == "cue" then ⟨4,6⟩ else {}
def volume (_ : Voice String) : Rat := 1
def query : Window := ⟨0,12,by decide⟩

#guard GainMix.firstExcess ds fade volume query (5/4) == some 4
#guard GainMix.peakTick ds fade volume query == 5
def factor := GainMix.fit ds fade volume query (5/4)
#guard factor == some (5/7)
#guard factor.map (fun k => GainMix.peak ds fade (fun v => volume v * k) query) == some (5/4)
```

`fit` returns the largest multiplier from zero through one that meets the budget at every tick in the window. A silent mix keeps its original settings even with a zero budget. A negative limit returns `none`. `GainMix.fit_spec` proves that any larger multiplier up to one would exceed the limit at the original peak tick.

`firstExcess` searches progressively longer prefixes for the first strict violation. The gain itself can rise and fall repeatedly. Once a prefix contains a violation, all longer prefixes contain one too. `GainMix.firstExcess_spec` proves that all earlier ticks pass, or that the whole window passes when the result is `none`.

### Keep dialogue fixed while reducing music

A loud opening plays alone. Later, dialogue and music overlap. Keep dialogue at its original volume and adjust both music cues with a ten-step slider. The opening peaks at tick 0. Once the music is quieter, the overlap at tick 6 sets the limit.

```lean
import Gamelib.Time.GainMix
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"opening",⟨0,4,by decide⟩⟩, ⟨(),"line",⟨6,10,by decide⟩⟩,
   ⟨(),"music",⟨6,9,by decide⟩⟩]
def ds := (VoicePool.mk 2 (fun _ => 0)).durations () clips
def flat (_ : Voice String) : Fade := {}
def volume (v : Voice String) : Rat :=
  match v.task with
  | "opening" => 2
  | "line" => 1
  | _ => 1/2
def fixed (v : Voice String) := v.task == "line"
def query : Window := ⟨0,12,by decide⟩

#guard GainMix.peakTick ds flat volume query == 0
#guard GainMix.fitSlider ds flat volume fixed 10 query (6/5) matches .ok 4
def adjusted := GainMix.sliderVolume volume fixed 10 4
#guard GainMix.peakTick ds flat adjusted query == 6
#guard GainMix.peak ds flat adjusted query == 6/5
#guard GainMix.fitSlider ds flat volume fixed 10 query (9/10) matches .error 6
```

Settings run from zero through the supplied step count. At setting 4, the opening contributes 4/5. The later overlap contributes 1 from dialogue and 1/5 from music. A budget of 9/10 is impossible because the dialogue alone reaches 1.

`fitSlider` searches the settings by binary search and recomputes the peak for each candidate. `fitSlider_spec` proves that every setting up to the returned value fits and every higher setting in range fails. An error gives a tick where every setting exceeds the budget. Zero steps leaves only the mute setting for adjustable voices. Playback decisions remain fixed, so muted sounds still occupy their channels.

### Require playback above a gain threshold

The intro starts at tick 1 and takes four ticks to reach full gain. At tick 3 its gain reaches one half. A higher-priority cue starts at tick 4. With one voice the intro gets just one tick at or above half gain. Two voices let it play all five qualifying ticks.

```lean
import Gamelib.Time.Fade
open Gamelib

def tracks : List (Booking Unit Nat) := [
  ⟨(),0,⟨1,8,by decide⟩⟩,⟨(),1,⟨4,10,by decide⟩⟩]
def fade (v : VoicePool.Voice Nat) : Fade := if v.task == 0 then ⟨4,2⟩ else {}
def threshold (_ : VoicePool.Voice Nat) : Rat := 1/2
def requirement (n : Nat) :=
  VoicePool.gainMinimum fade threshold (fun v => if v.task == 0 then n else 0)

#guard ((VoicePool.mk 1 id).gainDurations () tracks fade threshold).map Prod.snd == [1,6]
#guard match VoicePool.minimumFor () tracks (requirement 2) id with
  | .ok 2 => true
  | _ => false
#guard match VoicePool.minimumFor () tracks (requirement 6) id with
  | .error v => v.index == 0
  | _ => false
```

`gainDurations` counts consecutive qualifying ticks for each occurrence in booking order. It uses the scheduled ramps even if playback ends early. `gainDurations_iff` identifies the exact ticks when the voice is playing and its gain reaches the threshold. A threshold of zero includes silent ticks. A threshold above one yields zero ticks.

Use `gainMinimum` with `minimumFor` or `Scenario.minimum`. The conversion includes time spent below the threshold during the rise. If the requested count exceeds what the full window can provide, `Fade.requiredTicks` returns one tick more than the booking length so that the check fails for any pool size. `meets_gainMinimum_iff` proves the conversion for all bookings on the bus.

For a single sound or effect, `fade.gainTicks window level played` computes the count from the number of ticks played. It rounds the rising threshold up to the first qualifying tick and includes the last qualifying tick on the falling ramp. The calculation uses exact rational arithmetic without sampling each tick.

### Protect dialogue and replace the oldest ambience

Keep two voices on the effects bus. When another sound arrives, replace wind first, then music. Protect every other sound. If both voices are protected, reject the arrival.

```lean
import Gamelib.Time.VoiceStealing
open Gamelib VoicePool

def policy : Stealing String where
  limit := 2
  score _ v := match v.task with
    | "wind" => some 0
    | "music" => some 1
    | _ => none

def sounds : List (Booking String String) :=
  [⟨"fx","wind",⟨0,9,by decide⟩⟩, ⟨"fx","wind",⟨1,9,by decide⟩⟩,
   ⟨"fx","alert",⟨2,6,by decide⟩⟩, ⟨"fx","dialogue",⟨3,8,by decide⟩⟩,
   ⟨"fx","music",⟨4,9,by decide⟩⟩]

def trace := policy.frames (prepare "fx" sounds)
#guard trace.map (fun f => f.lost.map Voice.index) == [[],[],[0],[1],[4]]
#guard (snapshot trace 4).map Voice.task == ["alert","dialogue"]
#guard (snapshot trace 6).map Voice.task == ["dialogue"]
```

`score incoming incumbent` returns `none` to protect a voice or `some n` to allow replacement. The lowest score goes first. Ties favor removing the earliest start, then the earliest booking. To require a more important arrival, return `none` whenever the incumbent has equal or higher priority.

At each start tick the policy releases expired voices, then handles arrivals in booking order. A later arrival can displace one from the same tick. The frame lists only the final survivors in start order and records losses in decision order. Interrupted sounds never resume. Use [the resulting durations to check captions](Text.md#end-captions-when-a-voice-is-replaced). For simultaneous selection by fixed priority, use [the batch policy](#simulate-voice-stealing-on-an-audio-bus).

`Stealing.victim_spec` and `replace_oldest` characterize the removed voice and the order of survivors. `keep_protected` proves that one admission preserves protected voices. `frames_bound` proves that no frame exceeds the limit.

## Selection and scheduling

### Choose effects under a shared budget

Use `Capacity.select` when the first effect in priority order must play if it fits. Use `Capacity.allocate` when you want the greatest total value across the effects you play together.

This pool has ten units. Each pair gives the cost and value of one effect. The first effect costs six and scores nine. The other two fit together and score fourteen.

```lean
import Gamelib.Time.Allocation
open Gamelib

def effects : List (Nat × Int) := [(6,9),(5,7),(5,7)]
def pool : Capacity (Nat × Int) := ⟨10,Prod.fst⟩

#guard pool.select effects == [(6,9)]
#guard (pool.allocate Prod.snd effects).tasks == [(5,7),(5,7)]

def options := pool.frontier Prod.snd effects
#guard options.map (fun p => (p.used,p.score)) == [(0,0),(5,7),(6,9),(10,14)]
#guard (Capacity.Allocation.atMost options 7).tasks == [(6,9)]
```

Each occurrence can play once. The result keeps input order and reports `tasks`, `used` and `score`. Equal scores favor lower cost. If both match, the first differing input goes to the selection that includes it. This can include a free effect worth zero. Values are signed integers and costs are natural numbers.

For several budgets, compute `frontier` once at the largest limit. It lists the cheapest way to reach each improvement in score. Pass that list in order to `Allocation.atMost`. The search merges candidates by cost and discards choices that cannot improve the score. Its work depends on how many cost and score combinations survive each step. Large numbers of distinct tradeoffs can still make the search expensive.

`allocate_optimal` proves the budget, maximum score and minimum cost at that score. `frontier_optimal` gives the same guarantees for every smaller budget. `select_le_allocate` compares the score with any priority ordering. These guarantees cover one decision with additive values. For successive decisions, decide which tasks may stop or resume before building the next candidate list.

### Schedule uninterrupted clips on one channel

Use `Booking.schedule` when every selected clip must play from its fixed start to its fixed stop. The recap occupies the whole eight-tick window and scores eight. The intro and exit share a boundary at tick four and score nine together.

```lean
import Gamelib.Time.Playback
open Gamelib

abbrev Clip := Booking String (String × Int)
def queue : List Clip := [
  ⟨"voice",("exit",5),⟨4,8,by decide⟩⟩,
  ⟨"voice",("intro",4),⟨0,4,by decide⟩⟩,
  ⟨"voice",("recap",8),⟨0,8,by decide⟩⟩,
  ⟨"music",("theme",20),⟨0,8,by decide⟩⟩
]

def value (clip : Clip) := clip.task.2
def chosen := Booking.schedule value "voice" queue
#guard chosen.entries.map (·.task.1) == ["intro","exit"]
#guard chosen.score == 9

example (t : Nat) : (Capacity.activeAt "voice" chosen.entries t).length ≤ 1 :=
  Booking.schedule_single value "voice" queue t
```

Pass a signed value per booking and the owner of the resource. You can supply bookings in any order. The result lists the selected occurrences in playback order. Use separate calls for independent channels. Each channel allows one active booking at a time.

The scheduler sorts the start and stop events and scans backward. At each start, it compares skipping the clip with taking it plus the best schedule available at its stop. On equal totals it skips the current candidate. For equal starts the scan visits later input entries first. An empty schedule scores zero.

`Booking.schedule_optimal` proves that the result uses available occurrences, respects every selected window and scores at least as much as any compatible subset for the owner. `Booking.schedule_single` bounds the active count at every tick.

When all clips have equal value and the bus has a fixed number of channels, use [`Window.select`](Modeling.md#fit-the-most-requests-into-a-fixed-number-of-slots). Pass `Booking.slot` and filter the input to one bus before selection. Use `Booking.channels` to assign the retained clips to channels.

### Maximize playback value across a fixed channel pool

Use `Booking.scheduleWithin` when each clip has a score and can use any channel on its bus. Each selected clip needs one channel throughout its window.

With two channels, assigning the opening and closing cues to the first channel scores 16. The middle cues overlap, so the second channel can play only one of them for another 4. Planning both channels together scores 24. Put the opening and the second middle cue on one channel, then the first middle cue and the closing on the other.

```lean
import Gamelib.Time.WeightedAdmission
open Gamelib

abbrev Cue := Booking String (String × Int)
def clips : List Cue := [
  ⟨"fx", ("opening", 8), {start := 0, stop := 2}⟩,
  ⟨"fx", ("middle A", 4), {start := 1, stop := 3}⟩,
  ⟨"fx", ("middle B", 4), {start := 2, stop := 4}⟩,
  ⟨"fx", ("closing", 8), {start := 3, stop := 5}⟩,
  ⟨"fx", ("ambience", 1), {start := 0, stop := 5}⟩
]

def score (b : Cue) := b.task.2
def chosen := Booking.scheduleWithin score 2 "fx" clips
def tracks := Booking.channels "fx" chosen.entries
#guard chosen.score == 24
#guard tracks.length == 2
#guard (Booking.scheduleWithin score 3 "fx" clips).score == 25

example : tracks.length ≤ 2 :=
  (Booking.scheduleWithin_channels score 2 "fx" clips).1
```

The scheduler ignores other buses and clips with nonpositive scores. A zero-channel pool scores zero. Use `Booking.channels` for playback order. The entry order and the choice among tied maxima are unspecified.

`scheduleWithin_optimal` proves the score is maximal over all feasible subsets, including repeated occurrences. `scheduleWithin_channels` proves that the channel assignment uses each selected occurrence once, respects the channel count and plays each row in chronological order.

When all positive clips fit, the scheduler keeps them all. Otherwise it starts a new group whenever all earlier clips end at or before the next start. If every clip in a group shares a tick, the scheduler takes the highest scores up to the channel limit.

For other groups, it keeps the best score for each distinct list of active end times. The number of lists can grow exponentially when many overlapping clips have different end times. For one channel, use [the single-channel scheduler](#schedule-uninterrupted-clips-on-one-channel). For equal scores, use [maximum-count selection](Modeling.md#fit-the-most-requests-into-a-fixed-number-of-slots).

### Play every clip with the fewest channels

Use `Booking.channels` when each booking needs one interchangeable channel for its whole window. In this queue, the chime overlaps both lines. The two lines can reuse the same channel because one ends when the next begins.

```lean
import Gamelib.Time.Channels
open Gamelib

def queue : List (Booking String String) := [
  ⟨"dialogue","second line",⟨4,6,by decide⟩⟩,
  ⟨"dialogue","chime",⟨1,5,by decide⟩⟩,
  ⟨"dialogue","first line",⟨0,4,by decide⟩⟩,
  ⟨"music","theme",⟨0,8,by decide⟩⟩
]

def tracks := Booking.channels "dialogue" queue
#guard tracks.map (fun row => row.map Booking.task) ==
  [["first line","second line"],["chime"]]
#guard tracks.length == ({limit := 2} : Capacity String).peak "dialogue" queue
```

Each inner list gives one channel in playback order. The algorithm processes bookings by decreasing stop time, visiting equal stops in reverse input order. It uses the first channel with room before its earliest booking and opens a channel only when all existing channels are busy. For an empty pool you get an empty list.

`channels_packing` proves that every occurrence for the owner appears exactly once, including duplicates. `channels_order` proves chronological order. `channels_minimal` rules out a packing with fewer channels. Use `channels_fit_iff` to check an existing channel limit against the unit-cost overload report. These guarantees assume fixed windows, one channel per booking and no restrictions on which channel can play a clip.

## Routing and reassignment

### Route clips to eligible channels

Two channels can carry two clips at once. A long clip can use either channel, but it must keep that channel throughout playback. A short clip needs the left channel in the first half and another needs the right channel in the second half. The long clip has nowhere to play.

```lean
import Gamelib.Time.Routing
open Gamelib

abbrev Clip := Booking Unit String
def long : Clip := ⟨(), "line", ⟨0,4,by decide⟩⟩
def early : Clip := ⟨(), "early", ⟨0,2,by decide⟩⟩
def late : Clip := ⟨(), "late", ⟨2,4,by decide⟩⟩
def extra : Clip := ⟨(), "extra", ⟨4,5,by decide⟩⟩

def allowed (clip : Clip) :=
  match clip.task with
  | "early" => ["left"]
  | "late" => ["right"]
  | _ => ["left","right"]

#guard (Booking.routeChannels allowed [long,early]).map (·.map Prod.snd) ==
  some ["right","left"]
#guard Booking.channelOptions allowed [long,early] 0 == some ["right"]
#guard Booking.channelOptions allowed [long,early,late] 0 == some []
#guard Booking.channelOptions allowed [long,early] 2 == none
#guard (Booking.routeOn allowed [long,long] 0 "right").map (·.map Prod.snd) ==
  some ["right","left"]
#guard (Booking.routeChannels allowed [long,early,late]).isNone
#guard (Booking.channelConflict allowed [extra,long,early,late]).map (·.map Booking.task) ==
  some ["line","early","late"]
#guard match Booking.routePinned allowed [long,long,extra]
    [(2,"right"),(0,"left"),(1,"left")] with
  | .conflict pins => pins == [(0,"left"),(1,"left")]
  | _ => false
```

List eligible channels in preference order. `routeChannels` returns one booking and channel pair per input occurrence in input order. A channel can start another clip at the previous clip's stop. Equal channel IDs refer to the same resource across the entire input. For independent pools, include the pool ID in the channel ID or pass separate queues.

Use `channelOptions` to check which channels a booking can use in a complete routing. The long clip allows either channel on its own. With the early clip present, only the right channel works. A missing index gives `none`. An existing index in an impossible queue gives `some []`. Indices start at zero and distinguish repeated bookings.

Use `routeOn` to pin one occurrence and get a complete routing. The theorem `channelOptions_routeOn` proves that every listed channel has such a witness and that no other channel works. Options at different indices may require different routings. Use `classifyChannels` for the whole queue. It returns `.impossible`, `.unique pairs` or `.multiple first second` with two distinct routings.

Use `routePinned` to fix several channels at once. It keeps all bookings and isolates conflicting (index, channel) requests. Here the first two clips overlap. Both need the left channel under the requested pins. The third clip can keep its requested channel. `routePinned_sound` proves the guarantees for each result.

`routeChannels_valid` proves eligibility and freedom from overlaps. `routeChannels_none_iff` rules out every assignment when the search returns `none`. Use `channelConflict` to isolate a failing sublist. By `channelConflict_minimal`, removing any occurrence from it restores feasibility. Other conflicts may remain in the full queue. The sublist can depend on input order and can be larger than another conflict.

For other choices, use `Assignment.solve compatible rows`. Supply a list of candidates for each row. The predicate receives the earlier choice first for each pair. The search removes incompatible candidates from later rows and backtracks if necessary. Worst-case work grows exponentially. Conflict isolation can repeat the search once per input. For interchangeable channels, use [`Booking.channels`](#play-every-clip-with-the-fewest-channels).

### Keep channel changes within budget

A four-second line overlaps two consecutive two-second cues. All three prefer the left channel. Moving the line costs five points. Moving both cues costs six. A final cue starts when the line ends and must stay on the left.

```lean
import Gamelib.Time.Routing
open Gamelib

abbrev Clip := Booking Unit String
def clips : List Clip :=
  [⟨(),"line",⟨0,4,by decide⟩⟩, ⟨(),"early",⟨0,2,by decide⟩⟩,
   ⟨(),"late",⟨2,4,by decide⟩⟩, ⟨(),"final",⟨4,5,by decide⟩⟩]
def channels (_ : Clip) := ["left","right"]
def cost (request : Nat × String) := if request.1 == 0 then 5 else 3
def fixed := [(3,"left")]
def prefs := [(0,"left"),(1,"left"),(2,"left")]

#guard match Booking.routePreferred channels cost clips fixed prefs with
  | .assigned pairs missed total =>
    pairs.map Prod.snd == ["right","left","left","left"] &&
    missed == [(0,"left")] && total == 5
  | _ => false
#guard (Booking.routeWithin channels cost clips fixed prefs 4).isNone
#guard (Booking.routeWithin channels cost clips fixed prefs 5).map Prod.snd == some 5
```

Use zero-based booking indices for both lists. Each missed preference incurs its own cost. A channel outside a booking's eligible list makes a fixed pin impossible. As a preference it always incurs its cost. An out-of-range index in either list gives `.invalidRow` before the feasibility check. For `.impossible`, use `routePinned` with the fixed pins to diagnose the conflict.

`routePreferred_sound` proves that the routing keeps all bookings and fixed pins, reports the exact missed preferences and minimizes their total cost. Use `routeWithin` to start the search with an inclusive budget. It returns `some (pairs, total)` for a minimum-cost routing or `none` for invalid indices, infeasibility or insufficient budget. The theorems `routeWithin_valid` and `routeWithin_iff` cover these guarantees.

See [caption timing](Text.md#check-captions-against-audible-playback) to compare subtitles with actual playback after interruptions.
