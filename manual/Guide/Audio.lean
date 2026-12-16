import VersoManual
import Gamelib.Core.Slider
import Gamelib.Interaction.Basic
import Gamelib.Interaction.LightLayer
import Gamelib.Interaction.Rhythm.Transition
import Gamelib.Presentation.Feedback
import Gamelib.Presentation.LoopMix
import Gamelib.Presentation.LoopPlayback
import Gamelib.Presentation.Merge
import Gamelib.Presentation.SpatialAudio
import Gamelib.Time.Allocation
import Gamelib.Time.Capacity
import Gamelib.Time.Channels
import Gamelib.Time.CycleIntersection
import Gamelib.Time.Ducking
import Gamelib.Time.Fade
import Gamelib.Time.GainMix
import Gamelib.Time.LiveMix
import Gamelib.Time.LoadIndex
import Gamelib.Time.MixBalance
import Gamelib.Time.Playback
import Gamelib.Time.Routing
import Gamelib.Time.Runs
import Gamelib.Time.Segments
import Gamelib.Time.SnapshotLog
import Gamelib.Time.TrackBookings
import Gamelib.Time.TrackPeak
import Gamelib.Time.Tracks
import Gamelib.Time.Transition
import Gamelib.Time.VoicePlan
import Gamelib.Time.VoiceStealing
import Gamelib.Time.Voices
import Gamelib.Time.WeightedAdmission
import Gamelib.Verification.Observation

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Audio and channel scheduling" =>
%%%
tag := "audio"
%%%

# Check feedback on accepted and rejected inputs
%%%
tag := "audio-check-feedback-on-accepted-and-rejected-inputs"
%%%

A player can claim a reward once. The first press should play a chime. A second press should show a notice even though the game rejects the request. The UI in this example omits the notice.

Import `Gamelib.Verification.Observation`, `Gamelib.Presentation.Feedback`.

```lean
namespace AudioExamples.CheckFeedbackOnAcceptedAndRejectedInputs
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

def silent := reward.mapSignals (fun _ => ([] : List Output))

#guard silent.diagnoseInputIssue (feedback false) [()] 2 ==
  .failed [] false () true [] (.count 0 0)
#guard reward.diagnoseInputIssue (feedback false) [()] 2 ==
  .rejected [()] true () (.count 0 0)
#guard reward.diagnoseInputIssue (feedback true) [()] 2 == .unreachable
end AudioExamples.CheckFeedbackOnAcceptedAndRejectedInputs
```

Both failures return `.count 0 0` for the first cue requirement. {name Gamelib.System.diagnoseInputIssue}`System.diagnoseInputIssue` distinguishes the two attempts. The silent game accepts the first press, changes the claim flag from false to true and emits no signals. The original game rejects the second press after one successful claim. The missing notice is the error. Rejecting the duplicate claim is intentional.

{name Gamelib.InputReport.route}`InputReport.route` appends the failing input to the setup. {name Gamelib.System.diagnoseInputIssue_sound}`System.diagnoseInputIssue_sound` proves that the setup passes the check and reaches the reported state. The final attempt produces the reported diagnostic. An accepted failure includes only the final step’s signals.

The diagnostic receives the prior state, the attempted input and the result of `System.step`. Return `none` when the input meets the rule. A rejected input has no game events, so supply the UI response separately. Each attempt here has its own closed two-tick recording. Use {ref "systems-check-a-complete-feedback-recording"}[a complete recording] when response windows overlap across inputs.

`firstInputIssue` stops at the first issue or rejection. The search also stops that branch on a rejection, even if the rule accepts the rejection. Use {ref "audio-suppress-repeated-warnings-after-a-rejection"}[`System.withFeedback`] to keep processing inputs after a denial.

`findInputIssue_sound` proves that a found sequence is shortest. The limit includes the failing input. A cutoff excludes issues through that limit, and an unreachable result excludes them at every depth for the supplied inputs. An invalid certificate gives no verdict. By `findInputIssue_last`, the prefix before the last input replays successfully and the last attempt produces the reported issue.

# Change visual effects without changing play
%%%
tag := "audio-presentation-controls"
%%%

A rhythm game lets players reduce motion between taps. The next beat falls ten ticks after the previous scheduled beat. A tap before the scheduled tick is invalid. A late tap resets the streak. Keep the beat sound and judgement in the game log. Show the streak after each valid tap and add a spark on exact hits when motion is enabled.

Import `Gamelib.Interaction.Basic`.

```lean
namespace AudioExamples.BeatDisplay
open Gamelib

inductive Signal where
  | beat | grade (exactHit : Bool)
  deriving DecidableEq

inductive Visual where
  | streak (count : Nat) | spark | motion (enabled : Bool)
  deriving DecidableEq

def rhythm : Gamelib.System (Nat × Nat) Nat Signal where
  initial := (10,0)
  step s tick :=
    if tick < s.1 then none else
    let hit := tick == s.1
    some ⟨(s.1 + 10,if hit then s.2 + 1 else 0),[.beat,.grade hit]⟩

def paint (motion : Bool) (_ : Nat × Nat) (_ : Nat)
    (result : Change (Nat × Nat) Signal) : Change Bool Visual :=
  let streak := result.state.2
  ⟨motion,[.streak streak] ++ if motion && streak > 0 then [.spark] else []⟩

def toggle (_ : Bool) (_ : Nat × Nat) (enabled : Bool) : Change Bool Visual :=
  ⟨enabled,[.motion enabled]⟩

def display := rhythm.withPresentation true paint toggle

#guard (display.replay [.inl 10,.inr false,.inl 20]).any fun c =>
  c.state == ((30,2),false) && c.signals == [
    .inl .beat,.inl (.grade true),.inr (.streak 1),.inr .spark,
    .inr (.motion false),.inl .beat,.inl (.grade true),.inr (.streak 2)]
#guard (display.replay [.inr false,.inl 9]).isNone

example (path : List (Nat ⊕ Bool)) :
    (display.replay path).map (fun c =>
      Change.mk c.state.1 (c.signals.filterMap Sum.getLeft?)) =
      rhythm.replay (path.filterMap Sum.getLeft?) :=
  rhythm.withPresentation_replay true paint toggle path
end AudioExamples.BeatDisplay
```

Use {name Gamelib.System.withPresentation}`System.withPresentation` for controls such as camera changes, subtitles or motion settings that leave gameplay untouched. Send game actions through `.inl` and presentation controls through `.inr`. A control can read the game state and update presentation memory. An accepted game action emits game signals before presentation signals. A rejected game action stops the replay. Use {ref "audio-suppress-repeated-warnings-after-a-rejection"}[feedback on rejected inputs] when the log needs to continue after rejection.

{name Gamelib.System.withPresentation_replay}`System.withPresentation_replay` proves the equality above for every mixed input list. {name Gamelib.System.withPresentation_runFrom}`System.withPresentation_runFrom` also covers restored states and memory. {name Gamelib.System.withPresentation_reachable}`System.withPresentation_reachable` proves equality of reachable game states after dropping presentation memory. These guarantees concern the model. A renderer or audio engine can still drop a signal.

# Suppress repeated warnings after a rejection
%%%
tag := "audio-suppress-repeated-warnings-after-a-rejection"
%%%

A player can press Claim again after collecting a reward. Play a warning on the first rejected press and keep subsequent presses quiet.

Import `Gamelib.Interaction.Basic`, `Gamelib.Verification.Observation`.

```lean
namespace AudioExamples.SuppressRepeatedWarningsAfterARejection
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
end AudioExamples.SuppressRepeatedWarningsAfterARejection
```

`System.withFeedback` pairs game state with feedback memory. Its callback receives the previous memory, previous game state, input and optional game result. It returns the next memory and any feedback events. Rejections pass `none` and leave the game state unchanged. Each accepted step emits its game events (`.inl`) before the callback's events (`.inr`).

`withFeedback_run` proves that every input sequence runs to completion. Replay `acceptedInputs` on the original game to obtain the same game state and ordered game events. `withFeedback_reachable` proves that the set of reachable game states stays the same. Search also tracks feedback memory, so an unbounded counter can prevent the search from finishing within the limit. A Boolean flag suffices here.

# Count distinct pulses across layers
%%%
tag := "audio-count-distinct-pulses-across-layers"
%%%

A status light should blink twice. Three layers drive the same light. Treat it as on whenever any layer exceeds half gain.

Import `Gamelib.Time.Fade`, `Gamelib.Time.Runs`.

```lean
namespace AudioExamples.CountDistinctPulsesAcrossLayers
open Gamelib

def layers : List (Fade × Window) :=
  [(⟨2,0⟩,⟨0,4,by decide⟩),({},⟨4,6,by decide⟩),({},⟨7,9,by decide⟩)]

def lit := layers.filterMap fun (fade,slot) => fade.above slot (1/2)
#guard Window.onsets lit == [2,7]
#guard (Window.runs lit).map (fun w => (w.start,w.stop)) == [(2,6),(7,9)]
#guard (Window.onsetOverloads lit 5 1).isEmpty
private def checkResult1 : Bool :=
  (Window.onsetOverloads lit 6 1).map (fun (w,ss) => (w.start,w.stop,ss)) ==
    [(7,8,[2,7])]
#guard checkResult1
end AudioExamples.CountDistinctPulsesAcrossLayers
```

The second layer takes over at tick 4 with no dark tick between layers. Tick 6 separates the two pulses. At tick 7 a five-tick window includes ticks 3 through 7. A six-tick window also includes the first start at tick 2, so the limit of one start fails for one tick.

`Window.runs` sorts the input and merges overlapping or touching windows. `Window.onsets` counts a run starting at tick zero. `Window.mem_onsets` characterizes each start by the current and preceding ticks. Pass the full history when a pulse can begin before the period under review.

`Window.onsetOverloads` reports half-open intervals and the start ticks responsible for each violation. A zero-width window contains no starts. `Window.onsetOverloads_iff` relates each report to the count in `Window.recentOnsets`. Group layers by the signal they control. The check uses the supplied on/off intervals and does not simulate blending or measure screen luminance.

## Sample a timeline by subdividing windows
%%%
tag := "audio-sample-a-timeline-by-subdividing-windows"
%%%

Use `Window.sampleRuns` when a cheap check can settle an entire window. Return `some true` if every tick passes, `some false` if every tick fails and `none` to request a split. A single unresolved tick uses the exact sample.

Import `Gamelib.Time.Runs`.

```lean
namespace AudioExamples.SampleATimelineBySubdividingWindows
open Gamelib

def live (t : Nat) := decide (12 ≤ t ∧ t < 20)
def classify (w : Window) : Option Bool :=
  if w.stop ≤ 12 ∨ 20 ≤ w.start then some false
  else if 12 ≤ w.start ∧ w.stop ≤ 20 then some true
  else none

theorem sound (w : Window) (b : Bool) (h : classify w = some b)
    (t : Nat) (on : w.active t) : live t = b := by
  simp [Window.active] at on
  unfold classify at h
  split at h <;> simp [live] <;> grind

def view : Window := ⟨0,10^12,by decide⟩
#guard (Window.sampleRuns live classify view).map (fun w => (w.start,w.stop)) == [(12,20)]

example (t : Nat) :
    (∃ v ∈ Window.sampleRuns live classify view, v.active t) ↔ view.active t ∧ live t :=
  (Window.sampleRuns_spec live classify sound view).2 t
end AudioExamples.SampleATimelineBySubdividingWindows
```

`sampleRuns_spec` requires a proof that every definite classification agrees with every sample in that window. A wrong classification can skip ticks without evaluating them. Returning `none` everywhere visits every tick.

## Count pulses after alpha blending
%%%
tag := "audio-count-pulses-after-alpha-blending"
%%%

Use `LightLayer` when overlapping layers change the brightness at the same point. Supply relative luminance in linear light and opacity between zero and one. Draw from back to front over an opaque scene. A layer's fade multiplies its opacity.

Import `Gamelib.Interaction.LightLayer`.

```lean
namespace AudioExamples.CountPulsesAfterAlphaBlending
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
end AudioExamples.CountPulsesAfterAlphaBlending
```

Neither white layer alone exceeds half brightness on black. Together they reach three quarters. The opaque mask hides both at ticks 4 and 5. Moving it behind them leaves one continuous pulse.

`LightLayer.above_iff` proves that the returned runs contain exactly the observed ticks strictly above the cap. The result clips runs at the observation boundaries. To distinguish a new pulse from one already in progress, include the previous tick before counting starts and discard starts before the period of interest.

`LightLayer.bounds` encloses the samples in a window. The search splits windows whose bounds straddle the cap. In the worst case it can inspect every tick. This model assumes uniform layers at a single point and linear source-over blending. Supply the scene luminance in the range `[0,1]`. The model omits tone mapping, additive effects and spatial filtering.

# Merge clip and mix edits
%%%
tag := "audio-merge-clip-and-mix-edits"
%%%

A sound designer replaces the chime while a mixer changes its bus and gain. Each field accepts a one-sided change or two identical edits. Two different replacements for the same clip cause a conflict.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AudioExamples.MergeClipAndMixEdits
open Gamelib

abbrev Cue := Audio String String Nat
def chime : Cue := ⟨"bell","effects",80⟩
def replacement : Cue := ⟨"glass","effects",80⟩
def mix : Cue := ⟨"bell","ui",60⟩
#guard chime.mergeFields? replacement mix == some ⟨"glass","ui",60⟩
#guard chime.mergeFields? replacement {mix with clip := "harp"} == none
end AudioExamples.MergeClipAndMixEdits
```

For {ref "assets-merge-fields-inside-an-asset"}[mounted audio assets], pass `fun _ => Audio.mergeFields?` to `Assembly.mergeChangesWith`. Use mount requirements to check that the chosen clip can play on the resulting bus.

# Concurrent sounds
%%%
tag := "audio-concurrent-sounds"
%%%

## Give sound and effects a shared period
%%%
tag := "audio-give-sound-and-effects-a-shared-period"
%%%

A flash must start by tick 1 and fire a third time by tick 9. A chime starts at tick 3 and must wait until after tick 6 to sound again. These deadlines force a four-tick period. The two tracks keep their own start times.

Import `Gamelib.Time.Tracks`.

```lean
namespace AudioExamples.GiveSoundAndEffectsASharedPeriod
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
end AudioExamples.GiveSoundAndEffectsASharedPeriod
```

`Tracks.fit` chooses the feasible period nearest the requested value, then the nearest first tick for each listed key. Each {ref "controls-constrain-a-repeating-event-by-its-deadlines"}[schedule] uses a positive first tick. Use the same unit across tracks. A shared period keeps the time difference between corresponding events constant. It allows clips to overlap. Check their durations separately when channels are limited.

`Timing.events` returns the track and its zero-based occurrence index in chronological order. It includes tick 3 and excludes tick 11. Indices count from the start of the track, even for a window late in playback. The first appearance of each key determines tie order. Duplicate keys produce no extra events.

In `late`, the chime needs a period of at least five ticks, while the flash allows at most four. `Tracks.conflict` identifies two incompatible tracks. A track that cannot satisfy its own deadlines can appear twice.

## Count channels for repeating clips across a window
%%%
tag := "audio-count-channels-for-repeating-clips-across-a-window"
%%%

A bell starts at tick 1 and repeats every four ticks. Each ring lasts six ticks. At tick 6 the first two rings are still playing. Counting starts inside the playback window would miss both.

Import `Gamelib.Time.TrackBookings`.

```lean
namespace AudioExamples.CountChannelsForRepeatingClipsAcrossAWindow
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
end AudioExamples.CountChannelsForRepeatingClipsAcrossAWindow
```

`Timing.bookings` clips each occurrence to the window, including the start tick and excluding the stop tick. The task keeps its track key and original occurrence index. A zero duration produces no booking. A clip ending at the window start leaves the channel free. For a fixed channel assignment across several windows, pack their combined interval once. Separate calls can assign the same occurrence to different channels.

Use `Timing.demand` for a single tick. It counts concurrent occurrences directly from the first tick, period and duration of each distinct track. It skips elapsed cycles even when a long clip overlaps many later starts. `Timing.channels_iff` proves that the minimum channel count fits a budget exactly when demand stays within budget throughout the window. This assumes one interchangeable channel per active occurrence on the selected bus.

## Size a bus for indefinite playback
%%%
tag := "audio-size-a-bus-for-indefinite-playback"
%%%

A bell rings every four ticks, starting at tick 1. Each ring lasts ten ticks. A two-channel bus handles the first two rings. At tick 9 the third ring starts before the first one ends.

Import `Gamelib.Time.TrackPeak`.

```lean
namespace AudioExamples.SizeABusForIndefinitePlayback
open Gamelib Gamelib.Cadence

def loopTiming : Timing String := ⟨4,fun _ => 1,by decide⟩
def bus (_ : String) := "effects"
def duration (_ : String) := 10

#guard loopTiming.peakDemand ["bell"] bus duration "effects" == 3
#guard loopTiming.firstDemand ["bell"] bus duration "effects" 3 == some 9
#guard loopTiming.firstDemand ["bell"] bus duration "effects" 4 == none
end AudioExamples.SizeABusForIndefinitePlayback
```

`peakDemand` gives the minimum number of interchangeable channels that suffices for every finite playback window. `peakDemand_le_iff` proves this for all windows, including those that begin during a clip. The tracks share a positive period, have fixed durations and keep repeating. Each active occurrence uses one channel on its bus.

Pass the budget plus one to `firstDemand` to find the first overload. It returns `none` if the demand never reaches that threshold. Passing zero returns tick zero, even on an empty bus. `peakTick` gives one witness to the peak. Pass the result of `peakDemand` to `firstDemand` for the earliest such tick.

Demand can increase only at a clip start. At a fixed position within each period, demand never decreases across successive cycles. Once the first clip of each track has ended, the count at that position repeats. The peak calculation checks the distinct start positions and tick zero. The earliest-hit search uses binary search over cycle numbers at each position. Neither operation enumerates all ticks or builds a list of overlapping clips.

## Combine tracks with different periods
%%%
tag := "audio-combine-tracks-with-different-periods"
%%%

A bell rings every four ticks starting at tick 1. A tap sounds every six ticks starting at tick 3. Both clips last one tick. Each needs one channel, and the first overlap occurs at tick 9.

Import `Gamelib.Time.TrackPeak`.

```lean
namespace AudioExamples.CombineTracksWithDifferentPeriods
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
end AudioExamples.CombineTracksWithDifferentPeriods
```

`Mix.onBus` counts each key once and drops other buses and zero-duration clips. It computes the least common multiple of the remaining periods. `Mix.peakDemand_le_iff` proves that a channel budget covers the peak exactly when it covers every finite playback window.

Check `mix.startCount` before searching a long common period. It counts starts before merging simultaneous events. Here three bell starts and two tap starts give five. The phase search checks at most `startCount + 2` candidate ticks for the peak. For a single tick, `mix.demand t` counts active clips directly. For a short interval, `Cadence.bookings` skips earlier clips that have already ended.

## Find the first simultaneous start
%%%
tag := "audio-find-the-first-simultaneous-start"
%%%

Use `Cycle.intersect` for two repeating events or `Cycle.common` for a list. The result is a cycle whose first tick is the earliest simultaneous start and whose period is the least common multiple. The first two cycles below meet at tick 9 and every 12 ticks after that. Adding a third cycle shifts the first coincidence to tick 45.

Import `Gamelib.Time.CycleIntersection`.

```lean
namespace AudioExamples.FindTheFirstSimultaneousStart
open Gamelib

def bell : Cycle := ⟨1,4,by decide⟩
def tap : Cycle := ⟨3,6,by decide⟩

#guard (bell.intersect tap).any fun c => c.first == 9 && c.period == 12
#guard (Cycle.common [bell,tap,⟨0,5,by decide⟩]).any fun c =>
  c.first == 45 && c.period == 60
#guard (Cycle.common [bell,tap,⟨0,2,by decide⟩]).isNone
end AudioExamples.FindTheFirstSimultaneousStart
```

Two cycles can meet when the difference between their first ticks is divisible by the greatest common divisor of the periods. The calculation uses the extended Euclidean algorithm and respects both first ticks. `Cycle.common_spec` proves that the result covers exactly the ticks shared by every input. An empty list allows every tick starting at zero.

`Mix.upperBound` sums the individual track peaks. Each track reaches its peak once enough copies overlap, then reaches it again at every subsequent start. When these starts coincide, `Mix.peakDemand` uses the combined peak directly. `Mix.peakTick` can return this coincidence as its witness. For clips lasting several ticks, the combined peak can occur between starts. If the starts never coincide, the clips can still share a peak while playing.

`Mix.firstDemand` handles the first active clip and thresholds above the upper bound directly. If all clips last one tick, reaching the upper bound requires a simultaneous start. That query also avoids phase enumeration. For other thresholds, the search compares the cost of checking partial overlaps with the number of starts in a common period.

## Align a scene change with musical beats
%%%
tag := "audio-align-a-scene-change-with-musical-beats"
%%%

For tempo changes or fractional subdivisions, use {ref "modeling-schedule-bars-and-subdivisions-across-tempo-changes"}[`BeatGrid`] to find the next playback tick or list the beats due in an audio buffer.

A bell and a tap start together at ticks 9, 21 and 33. A scene change can start at tick 9, but the cue closes at tick 10. With one tick of possible delay, tick 21 is the first shared beat that leaves enough time.

Import `Gamelib.Time.Transition`.

```lean
namespace AudioExamples.AlignASceneChangeWithMusicalBeats
open Gamelib

def bell : Cycle := ⟨1,4,by decide⟩
def tap : Cycle := ⟨3,6,by decide⟩
def cue := TransitionRule.during [⟨5,10,by decide⟩,⟨20,24,by decide⟩]

#guard cue.earliestOn? bell 1 30 == some 5
#guard cue.earliestAligned? [bell,tap] 1 30 == some 9
#guard (cue.tolerate 1).earliestAligned? [bell,tap] 1 30 == some 21
#guard (cue.tolerate 1).earliestAligned? [bell,tap] 1 20 == none
#guard (cue.onCycle bell).earliest? 0 7 == some 1
end AudioExamples.AlignASceneChangeWithMusicalBeats
```

`earliestOn?` and `earliestAligned?` accept inclusive tick bounds and return an absolute tick. They align the request with a beat. The actual cut may occur later if the game delays it. Combine the cue with {ref "transitions-find-a-cut-that-fits-graphics-audio-and-cue-timing"}[loading budgets] before applying `tolerate` to require every possible cut to fit.

`onCycle` converts a tick rule to a rule on zero-based occurrence indices. In the example, bell occurrence 1 lands at tick 5. Apply `tolerate` before `onCycle` to measure delay in ticks, or after it to measure delay in occurrences.

`earliestAligned_spec` proves that the chosen tick is the first passing occurrence of every cycle in the range. Incompatible cycles give `none`. An empty list permits every tick. The search uses `Cycle.common` and maps changes in the rule to occurrence indices without enumerating every beat.

## Prepare a scene across tempo changes
%%%
tag := "audio-prepare-a-scene-across-tempo-changes"
%%%

The music slows at beat 4 and speeds up at beat 6. The first permitted bar starts at tick 4500. Preparation takes 300 to 400 ticks. A wait limit of 100 ticks forces the request to start at tick 4100. With 150 ticks of waiting available, it can start at tick 4050.

Import `Gamelib.Interaction.Rhythm.Transition`.

```lean
namespace AudioExamples.PrepareASceneAcrossTempoChanges
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def song := (intro.toMap.change 4 60).change 6 240
def bars : BeatGrid := { step := 4 }
def request := TransitionRule.during [Window.mk 3900 4101]
def cut := TransitionRule.during [Window.mk 2001 4501]
def duration : Interval Nat := ⟨300,400,by decide⟩

#guard cut.earliestOnGrid? bars song 0 4500 == some 4500
#guard request.bufferedOnGrid? cut duration bars song 2000 4500 99 == none
#guard request.bufferedOnGrid? cut duration bars song 2000 4500 100 == some ⟨4100,4500⟩
#guard request.bufferedOnGrid? cut duration bars song 2000 4500 150 == some ⟨4050,4500⟩

def starts := TransitionRule.during [Window.mk 1000 1001, Window.mk 4100 4101]
def anyCut := TransitionRule.all []
#guard starts.bufferedOnGrid? anyCut duration bars song 2000 4500 700 == some ⟨1000,2000⟩
#guard starts.minimumHoldOnGrid? anyCut duration bars song 2000 4500 == some (100,⟨4100,4500⟩)
end AudioExamples.PrepareASceneAcrossTempoChanges
```

`Gamelib.Interaction.Rhythm.Transition` imports `Gamelib.Time.Transition`. The queries take inclusive cut bounds in clock ticks. Only the cut must land on a {ref "modeling-schedule-bars-and-subdivisions-across-tempo-changes"}[grid position]. The request can precede the lower bound.

`onGrid` converts a tick rule to a rule on grid indices. It maps each reset boundary through the tempo map and keeps all positions due at the same tick together. `earliestOnGrid_spec` proves the search returns the earliest passing tick or rules out all grid positions in the range. The search skips positions before the lower bound.

`bufferedOnGrid_spec` proves that one request and cut work for every duration in the interval. The scheduler minimizes the cut tick, then the request tick. If it returns `none`, no pair meets all conditions. The scene must be able to wait after preparation finishes.

Use `minimumHoldOnGrid?` to size the waiting allowance. In the second example, the cut at tick 2000 can require 700 ticks of waiting. Waiting for the next bar lets the game start preparation at tick 4100 and hold the prepared scene for at most 100 ticks.

`minimumHoldOnGrid_spec` proves that the result minimizes the allowance, then the cut tick, then the request tick. A result of `none` rules out every allowance. `minimumHoldOnGrid_exact` proves that the shortest preparation uses the entire allowance. The scheduler uses binary search between zero and the upper cut bound.

For shared memory or audio limits, {ref "transitions-keep-a-musical-cut-within-the-resource-budget"}[check the resource budget across all three phases].

## Start preparation before a beat
%%%
tag := "audio-start-preparation-before-a-beat"
%%%

A scene can start preparing during ticks 2 through 4. The music tracks meet at tick 9, when the screen can change. With exactly five ticks of preparation, issue the request at tick 4. If the transition can take five to seven ticks, the request can start at tick 2.

Import `Gamelib.Time.Transition`.

```lean
namespace AudioExamples.StartPreparationBeforeABeat
open Gamelib

def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]

#guard request.plan? cut ⟨5,5,by decide⟩ beats 8 11 == some ⟨4,9⟩
#guard request.plan? cut ⟨5,7,by decide⟩ beats 8 11 == some ⟨2,9⟩
#guard request.plan? cut ⟨1,4,by decide⟩ beats 8 11 == none
end AudioExamples.StartPreparationBeforeABeat
```

`plan?` returns the request tick followed by the actual cut tick. Its inclusive search bounds and all cycles constrain the cut. The request can precede the lower bound. Use a request rule to specify when preparation may start. The lead interval includes both endpoints. An empty cycle list removes beat alignment.

`withLead` converts a request rule into a rule on possible cuts. Use `requestFor?` to recover the earliest request for a chosen cut. `plan_spec` proves that the result minimizes the cut tick, then the request tick, and that `none` excludes every valid pair.

The scheduler chooses a duration within the lead interval. If the preparation time varies, the game can hold the result for a beat or {ref "transitions-allow-for-a-delayed-scene-change"}[check the full delay range] when the cut must happen immediately upon completion.

## Hold a prepared scene until the beat
%%%
tag := "audio-hold-a-prepared-scene-until-the-beat"
%%%

Preparation takes two to four ticks. The game can start it at ticks 2, 3 or 4. To hit the shared beat at tick 9, start at tick 4 and allow up to three ticks of waiting. The fastest preparation finishes at tick 6 and waits three ticks. The slowest finishes at tick 8 and waits one.

Import `Gamelib.Time.Transition`.

```lean
namespace AudioExamples.HoldAPreparedSceneUntilTheBeat
open Gamelib

def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩

#guard request.bufferedPlan? cut duration beats 8 11 2 == none
#guard request.bufferedPlan? cut duration beats 8 11 4 == some ⟨3,9⟩
#guard request.minimumHold? cut duration beats 8 11 == some (3,⟨4,9⟩)
#guard (List.range' 2 3).map (TransitionRule.Plan.mk 4 9).waitAfter == [3,2,1]
end AudioExamples.HoldAPreparedSceneUntilTheBeat
```

`bufferedPlan?` takes a maximum wait in ticks. It chooses the earliest feasible cut and then the earliest request. `minimumHold?` minimizes the waiting allowance first and uses the same tie order. Both methods require a single plan that works for every preparation duration in the closed interval. Use {ref "transitions-reserve-memory-while-waiting-for-a-beat"}[storage rules] to check memory during the wait. To limit clip starts and graphics memory together, {ref "transitions-schedule-a-cut-under-audio-and-memory-limits"}[combine the audio and graphics rules].

`buffered_iff` proves that checking the latest completion and the longest wait covers all possible durations. `Buffered.waitAfter` proves the wait reaches the target tick within the allowance. `minimumHold_exact` proves the shortest preparation uses the entire minimum allowance. These guarantees assume the game can trigger the cut at the chosen tick after preparation finishes.

For a custom planner, `minimumHoldFor_spec` accepts a proof that each fixed allowance yields the earliest feasible cut and request or excludes all plans. Any extra condition on the plan must be independent of the allowance. `Buffered.tighten` shows that a feasible plan stays feasible with the wait implied by the shortest preparation.

## Find the first overlap of recurring windows
%%%
tag := "audio-find-the-first-overlap-of-recurring-windows"
%%%

A light stays on for two ticks every four ticks, starting at tick 0. A chime lasts two ticks every six ticks, starting at tick 1. Their start times never coincide. Both are active at tick 1.

Import `Gamelib.Time.TrackPeak`.

```lean
namespace AudioExamples.FindTheFirstOverlapOfRecurringWindows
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
end AudioExamples.FindTheFirstOverlapOfRecurringWindows
```

Each pulse covers its start and excludes its end. A zero width never activates. A width at least as long as the period keeps the pulse active from its first tick onward. An empty list accepts tick zero. `Pulse.firstCommon_spec` proves that the reported tick is the first overlap and that `none` rules out any overlap.

For a clip lasting ten ticks on a four-tick cycle, three copies overlap for two ticks after the third start and after each later start. `Cycle.peakPulse` describes those two-tick windows. `Mix.peakPulses_iff` proves that all tracks reach their individual peaks together exactly when the combined demand reaches `Mix.upperBound`.

`Cycle.Pulse.combinations` multiplies the number of active offsets per pulse, counting uninterrupted coverage as one offset. The product can grow quickly. For the upper bound, `Mix.firstDemand` uses the window calculation when the product is at most `mix.startCount`. Otherwise it searches the start phases. If no common peak exists, the next step checks which tracks can peak together.

## Size a bus when only some tracks can peak together
%%%
tag := "audio-size-a-bus-when-only-some-tracks-can-peak-together"
%%%

Two clips start on opposite tick parities and repeat every six and ten ticks. Each lasts three periods plus one tick. Once playback builds up, each track keeps three copies active. The fourth copy lasts one tick on each start. Those extra copies can never coincide, so seven channels suffice.

Import `Gamelib.Time.TrackPeak`.

```lean
namespace AudioExamples.SizeABusWhenOnlySomeTracksCanPeakTogether
open Gamelib Gamelib.Cadence

def rhythm (k : Bool) : Cycle :=
  if k then ⟨0,6,by decide⟩ else ⟨1,10,by decide⟩
def mix := Mix.onBus [true,false] rhythm (fun _ => ())
  (fun k => 3 * (rhythm k).period + 1) ()

#guard mix.upperBound == 8 && mix.peakDemand == 7
#guard mix.firstDemand 7 == some 24
#guard mix.firstDemand 8 == none
#guard mix.overlapCount == 4 && mix.startCount == 8
end AudioExamples.SizeABusWhenOnlySomeTracksCanPeakTogether
```

`Mix.overlapCount` bounds the number of combinations to check when any subset of tracks can peak. Each track contributes one choice for its baseline plus one for each possible peak offset. The count can grow exponentially with the number of tracks. When it exceeds `startCount`, the fallback uses start phases instead. Both methods include the buildup before the first clip ends.

For recurring UI or effect windows, `Cycle.Pulse.concurrent` counts how many windows are active at a tick. It counts each window once, even when its own repetitions overlap. `Cycle.Pulse.overlaps` returns cycles paired with guaranteed counts. At each tick the largest count among the cycles firing then equals the actual count, as proved by `overlaps_spec`. Different pairs can describe the same tick, so adding their counts would overstate demand.

## Limit overlapping sounds and effects
%%%
tag := "audio-limit-overlapping-sounds-and-effects"
%%%

Three sounds play on a bus with two voices. At tick 4 the bus needs an extra voice. Two sounds end at tick 5.

Import `Gamelib.Time.Capacity`.

```lean
namespace AudioExamples.LimitOverlappingSoundsAndEffects
open Gamelib

def bus : Capacity Nat := { limit := 2 }
def sounds : List (Booking Unit Nat) :=
  [⟨(),8,⟨0,5,by decide⟩⟩,⟨(),4,⟨3,10,by decide⟩⟩,⟨(),3,⟨4,5,by decide⟩⟩]
#guard bus.profile () sounds == [(0,1),(3,2),(4,3),(5,1),(10,0)]
#guard bus.peak () sounds == 3
#guard bus.peakTime () sounds == 4
#guard bus.peakDuring () sounds ⟨3,4,by decide⟩ == 2
#guard bus.peakDuring () sounds ⟨3,5,by decide⟩ == 3
#guard bus.overloads () sounds == [4]
#guard (bus.overloadSpans () sounds).map (fun w => (w.start,w.stop)) == [(4,5)]
private def checkResult1 : Bool :=
  (bus.overloadWindows () sounds).map (fun (w,ids) => (w.start,w.stop,ids)) ==
    [(4,5,[8,4,3])]
#guard checkResult1
#guard bus.select (Capacity.activeAt () sounds 4) [ascending id] == [3,4]
end AudioExamples.LimitOverlappingSoundsAndEffects
```

Use one owner per resource pool. Each task costs one unit unless you supply a cost function. `peak` gives the smallest limit that covers every tick. `peak_spec` proves that `peakTime` returns the first tick with that load, including tick zero when all loads are zero. The search checks booking boundaries, so a long silence adds no work.

Use `profile` for a timeline of (tick, load) pairs. The sweep sorts starts and stops, then records one sample after all changes at each boundary. `mem_profile` and `profile_order` prove that each boundary appears once, in increasing order, with the same load as `loadAt`.

Use `overloads` for start ticks or `overloadSpans` for half-open windows. Each window includes its start and excludes its stop. `overloadSpans_iff` proves that the windows cover exactly the ticks where demand exceeds capacity. A boundary splits a window even when one task replaces another at the same cost.

Request `overloadWindows` when you also need the active tasks in booking order, including duplicates. This report can grow quadratically if many tasks stay active across many boundaries. Use `overloadSpans` to avoid building those lists.

`overloadWindows_iff` proves that the report covers exactly the ticks above the limit and lists the tasks active at each tick. `overloadWindows_unique` rules out distinct windows covering the same tick. `peak_le_iff` connects the budget check to an empty list of overloads.

Use `select` at each scheduling decision. Equal ranks retain input order. Tasks that exceed the remaining budget leave room for later tasks. The caller decides whether a skipped effect can resume. Use `Timeline.debounce` before booking if repeated triggers should merge.

## Compare extra reservations on one timeline
%%%
tag := "audio-compare-extra-reservations-on-one-timeline"
%%%

A bus already carries two sounds at tick 4. Adding one sound there reaches the limit of three. Adding two would exceed it. Compare both proposals from the same index.

Import `Gamelib.Time.LoadIndex`.

```lean
namespace AudioExamples.CompareExtraReservationsOnOneTimeline
open Gamelib

def bus : Capacity String := {limit := 3}
def sounds : List (Booking Unit String) :=
  [⟨(),"wind",⟨0,6,by decide⟩⟩,⟨(),"chime",⟨4,8,by decide⟩⟩]
def original := LoadIndex.build bus () sounds 12
def overlap : Window := ⟨4,6,by decide⟩
def oneMore := original.add overlap 1
def twoMore := original.add overlap 2

#guard original.peakDuring overlap == 2
#guard oneMore.peakDuring overlap == bus.limit
#guard twoMore.peakDuring overlap == 4
#guard oneMore.firstExcess ⟨0,12,by decide⟩ bus.limit == none
#guard twoMore.firstExcess ⟨0,12,by decide⟩ bus.limit == some (4,4)
#guard twoMore.firstExcess ⟨5,8,by decide⟩ bus.limit == some (5,4)
#guard twoMore.peakDuring ⟨6,8,by decide⟩ == 1
#guard twoMore.peakDuring ⟨12,20,by decide⟩ == 0

example (w : Window) (inside : w.stop ≤ 12) :
    original.peakDuring w = bus.peakDuring () sounds w :=
  (LoadIndex.build_represents bus () sounds 12).peakDuring_eq bus () sounds w
    (by simpa using inside)
end AudioExamples.CompareExtraReservationsOnOneTimeline
```

`firstExcess` returns the first tick above the limit inside the query and the load at that tick. A query starting during an overload reports its own start. Equality passes. The search skips spans whose peak fits the limit. `Represents.firstExcess_spec` proves the reported load and excludes earlier failures in the query. `Represents.firstExcess_none` equates a clean result with a passing peak check.

The last argument of `build` is the exclusive stop tick. Both updates and queries ignore ticks at or past that horizon. A query entirely outside it returns zero. Use `LoadIndex.empty stop` to start without bookings.

`add` takes a nonnegative cost in the same units as the pool. It returns a new index and preserves earlier versions. It records demand even above the limit. Each addition or query visits a logarithmic number of nodes in the horizon. The index splits a span only when an update covers part of it.

`build_represents` relates the index to the chosen owner's scheduled load. `Represents.add` describes the updated cost at every indexed tick. `Represents.peakDuring_iff` proves that a peak fits a budget exactly when every indexed tick in the query fits.

## Duck music during playback
%%%
tag := "audio-duck-music-during-playback"
%%%

Use one request list per target mix. Give each source a positive reduction in decibels and set attack and release in playback ticks. At each tick, subtract the largest current reduction from the target level in dB. Each request has its own ramp, so overlapping requests never add their depths.

Import `Gamelib.Time.Ducking`.

```lean
namespace AudioExamples.DuckMusicDuringPlayback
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
end AudioExamples.DuckMusicDuringPlayback
```

The default ramp uses the known playback length. Clip 2 takes the only voice at tick 3. Clip 1 reaches 4 dB on its last audible tick, tick 2, because the attack shortens to fit playback. Release starts at full depth on tick 3 and ends at zero on tick 5. A zero release drops to zero at the cut. Rejected clips and clips whose rule returns `none` produce no request.

Use `fixedAttack` to model interruptions that the mixer cannot predict. The attack still takes 9 ticks to reach 4 dB, so playback ends with only 8/9 dB of attenuation. Release starts from that value. A one-tick clip with a nonzero attack never lowers the mix and produces no request. `Request.fixedAttack_active` proves that during playback the reduction depends only on the original rule and elapsed time. `Request.fixedAttack_stable` guarantees that repeating the conversion preserves the result.

`Duck.firstGap` merges the intervals that meet the threshold without visiting every tick. It returns the first tick below the threshold or `none` if the entire window passes. Nonpositive thresholds always pass. `Duck.firstGap_spec` proves both outcomes.

To check recovery, pass the deadline and the end of the monitoring period as a window to `Duck.firstExcess`. At tick 4 the mix still carries 2 dB of attenuation. A cap of 2 dB passes, but a requirement to restore the original level fails until tick 5. The check includes new triggers anywhere in the window. A negative cap fails at the start even with no requests. `Duck.firstExcess_spec` proves that the result is the earliest violation or that the whole window passes.

Use {ref "text-check-captions-across-ducking-intervals"}[the caption coverage check] when a bus reduction changes which ticks require subtitles.

## Simulate voice stealing on an audio bus
%%%
tag := "audio-simulate-voice-stealing-on-an-audio-bus"
%%%

A warning interrupts a long ambient sound on a bus with one voice. A second ambient request arrives while the warning plays. The bus falls silent when the warning ends because neither ambient request resumes.

Import `Gamelib.Time.Voices`.

```lean
namespace AudioExamples.SimulateVoiceStealingOnAnAudioBus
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
private def checkResult1 : Bool :=
  (bus.durations "effects" sounds).map (fun (v,n) => (v.index,n)) ==
    [(0,3),(1,2),(2,0)]
#guard checkResult1
end AudioExamples.SimulateVoiceStealingOnAnAudioBus
```

Use `VoicePool.required` to size the bus before choosing priorities. All three original windows overlap at tick 4, so preserving every sound takes three voices. `required_iff` proves that this minimum works for any priority function.

Use `bus.firstLoss` to inspect the earliest interruption or rejection without processing later batches. Here the first loss happens at tick 3, before peak demand. `firstLoss_spec` proves that the original demand first exceeds the limit at this tick. Later demand still counts interrupted clips until their scheduled stops, so a later overload need not cause another loss.

Use `VoicePool.prepare` once when testing several limits or priority functions on the same bus. It indexes bookings by start tick and preserves input order within each batch. `schedule.frames bus` returns the same trace as `bus.frames "effects" sounds`. The theorem `prepared_firstLoss` proves that both ways of finding the first loss agree.

Each booking takes one voice. `VoicePool.frames` groups starts on the selected bus by tick. It releases expired voices before ranking the remaining voices and new requests together. Higher scores win. Equal scores preserve the incumbent first, then the earlier input occurrence. Indices start at zero in the original booking list across all buses.

Each frame lists the voices still playing after the decision. `started` selects new admissions. `lost` combines interrupted voices and rejected arrivals. Natural endings never appear in `lost`. Reuse a trace with `snapshot` for repeated queries, including ticks without a frame. `playingAt` builds the trace for a single query.

Use `durations` to check how much of each sound plays. The first wind plays for three ticks, the warning plays for two and the rejected wind plays for zero. The result follows booking order on the selected bus. `duration_iff` proves that an occurrence with duration `n` appears in `playingAt` exactly from its scheduled start up to, but excluding, `start + n`. The calculation visits start batches and indexes losses by booking number, so it does not need to sample every tick.

`frames_valid` proves that every arrival appears once, a loss requires a full pool, and no lost voice outranks a survivor. `no_resumption` excludes lost occurrences from all later frames. A new booking of the same clip can play again. The model assumes fixed priority and immediate cuts. It does not model fades or virtual playback.

### Guarantee a minimum playback time
%%%
tag := "audio-guarantee-a-minimum-playback-time"
%%%

A wind loop starts at tick 0. A higher-priority warning arrives at tick 3 and lasts two ticks. A second wind request arrives at tick 4. Keeping every clip requires three voices, but one voice can play the first two ticks of wind and the entire warning.

Import `Gamelib.Time.Voices`.

```lean
namespace AudioExamples.GuaranteeAMinimumPlaybackTime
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
private def checkResult1 : Bool :=
  match VoicePool.minimumFor () sounds need priority with
    | .ok n => n == 1
    | .error _ => false
#guard checkResult1

def bus : VoicePool String := ⟨1,priority⟩
#guard (bus.shortfalls () sounds need).isEmpty
private def checkResult2 : Bool :=
  (bus.shortfalls () sounds (fun _ => 1)).map (fun (v,n) => (v.index,n)) == [(2,0)]
#guard checkResult2
end AudioExamples.GuaranteeAMinimumPlaybackTime
```

The minimum counts consecutive ticks from the scheduled start. Zero allows a request to be rejected. All requests still compete for voices until their scheduled end or interruption. A minimum changes the check without changing playback.

`shortfalls` returns the missed occurrences and their actual durations in booking order. `shortfalls_empty_iff` connects an empty report to playback at every required tick. `minimumFor_spec` proves the smallest passing pool size for the supplied priorities. An `.error` identifies a request whose minimum exceeds its entire booking, which no pool size can fix.

The search reuses the start batches while testing sizes below peak demand. If every clip must finish, the answer follows directly from peak demand.

### Choose priorities for a fixed voice limit
%%%
tag := "audio-choose-priorities-for-a-fixed-voice-limit"
%%%

The effects bus has one voice. Keeping the wind playing costs two missed warning ticks and four missed ticks of the second wind. Interrupting the wind for the warning costs seven ticks of the first wind and four of the second. The interruption becomes cheaper when each missed warning tick costs six points.

Import `Gamelib.Time.Voices`.

```lean
namespace AudioExamples.ChoosePrioritiesForAFixedVoiceLimit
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
private def checkResult1 : Bool :=
  (winner.shortfalls () sounds need).map (fun (v,n) => (v.index,n)) == [(0,3),(2,0)]
#guard checkResult1
end AudioExamples.ChoosePrioritiesForAFixedVoiceLimit
```

`shortfallCost` charges each occurrence for the ticks missing from its requested minimum. Extra playback earns no credit. A zero weight waives the charge while the sound still competes for a voice. With positive weights, `shortfallCost_zero_iff` proves that a zero score means every occurrence meets its minimum and conversely.

`bestPriority` groups starts once and simulates each supplied policy. It returns the first policy with the lowest cost and its score, or `none` for an empty candidate list. `bestPriority_spec` proves optimality for this bus, booking list, voice limit and set of candidates. An impossible minimum still incurs a charge. Use `minimumFor` to check whether the requested durations are possible.

### Share one priority policy across scenes
%%%
tag := "audio-share-one-priority-policy-across-scenes"
%%%

A short notification and a longer voice line start together on a bus with one voice. In the lobby, missing the notification costs one point and losing the line costs three. The tutorial requires the notification to play. Its minimum rules out the cheaper lobby policy.

Import `Gamelib.Time.VoicePlan`.

```lean
namespace AudioExamples.ShareOnePriorityPolicyAcrossScenes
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
end AudioExamples.ShareOnePriorityPolicyAcrossScenes
```

Each `Scenario` simulates its own bookings from silence. Use separate limits for different devices or buses. A policy must meet every `minimum`, even in scenes with zero frequency. For passing policies, multiply each scene's `shortfallCost` by its `frequency` and sum the results. By default the minimum is zero, the target is the full booking and both weight and frequency are one.

`bestAcross_spec` proves that the winning policy meets every minimum and minimizes this total among the supplied candidates. Ties favor the first candidate. An empty scene list gives every candidate a score of zero. The result is `none` if no candidate passes, including when the candidate list is empty.

For repeated comparisons, `scene.prepareScore` returns a function from priorities to an optional score. A failed minimum yields `none`. Use `VoicePool.prepareDurations` to reuse the same booking index when comparing actual playback times across pools.

### Carry playback across scene transitions
%%%
tag := "audio-carry-playback-across-scene-transitions"
%%%

A music cue starts at tick 1 in a three-tick intro. A line of dialogue starts when the next scene opens at tick 3. The music can continue until tick 9. With one voice, equal priorities leave the music playing and reject the line. A policy that favors speech plays the full line and cuts the music after two ticks.

Import `Gamelib.Time.Segments`, `Gamelib.Time.VoicePlan`.

```lean
namespace AudioExamples.CarryPlaybackAcrossSceneTransitions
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

private def checkResult1 : Bool :=
  match Segment.compile [introScene,conversation] with
    | .error _ => false
    | .ok bs =>
      let run : Scenario Unit String := {
        bus := (), bookings := bs, limit := 1
        minimum := fun v => if v.task == "speech" then 2 else 0 }
      bestAcross [run] [false,true] rank == some (true,6)
#guard checkResult1
end AudioExamples.CarryPlaybackAcrossSceneTransitions
```

`Booking.Segment.compile` adds each segment's duration to the next start time. A booking ends at the segment boundary if it would overrun and `carry` is false. A carried booking keeps its original duration even past the final segment. It still competes for a voice and can be interrupted. Use one pool limit and priority policy for the entire run on each bus.

A booking must start before the end of its own segment. A start at the boundary belongs at tick zero of the next segment. The first invalid start returns a `StartError` with zero-based segment and local booking indices, local start and duration. The optional offsets for time and segment numbering both default to zero.

`compile_iff` characterizes successful compilation. `compile_length` and `compile_at` prove that every booking keeps its position in concatenated input order, including bookings on other buses. `place_active` relates global playback windows to local ticks and the exit rule.

### Crossfade two clips
%%%
tag := "audio-crossfade-two-clips"
%%%

The outgoing track runs from tick 1 to tick 8. The next track starts at tick 4 and ends at tick 10. The four-tick overlap sets the length of both ramps. To schedule this across a scene boundary at tick 4, mark the outgoing track for carry and start the incoming track at local tick zero.

Import `Gamelib.Time.Fade`.

```lean
namespace AudioExamples.CrossfadeTwoClips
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
end AudioExamples.CrossfadeTwoClips
```

`Fade.crossfade` requires the second window to start during the first window or at its end and finish at or after the first end. Adjacent windows switch immediately. A gap or reversed endpoints yield `none`. During the overlap, `crossfade_gains` gives the exact linear fractions and `crossfade_sum` proves that the scheduled gains sum to one. This describes gain coefficients. Perceived loudness depends on the signals.

`VoicePool.gains` samples the surviving voices in snapshot order. A voice at zero gain still occupies a channel. With one voice the higher-priority loop interrupts the intro at tick 4 and starts at zero gain. Playback minimums measure time occupying a voice, including silent ticks.

For an individual sound or visual effect, sample `Fade.gain` with independent `rise` and `fall` durations in ticks. Each duration defaults to zero and is capped at the window length. Overlapping ramps use the smaller value, so a short clip can stay below full gain. Outside the half-open window the gain is zero.

`Fade.above` returns the window where scheduled gain strictly exceeds a cap, or `none` if no tick qualifies. The incoming clip reaches half gain at tick 6 and exceeds it at tick 7. The result stays within the scheduled window even for a negative cap. If playback ends early, restrict the result to the ticks actually played.

### Crossfade looping scenes
%%%
tag := "audio-crossfade-looping-scenes"
%%%

Both scenes use two logical channels. Rain keeps playing while the music changes. The mixer needs three voices throughout the four-tick overlap, including the first tick when the incoming track is silent.

Import `Gamelib.Presentation.LoopMix`.

```lean
namespace AudioExamples.CrossfadeLoopingScenes
open Gamelib

def menu : LoopScene String String :=
  ⟨[("music","theme"),("weather","rain")]⟩
def harbor : LoopScene String String :=
  ⟨[("weather","rain"),("music","docks")]⟩
def mix := menu.crossfade harbor ⟨12,16,by decide⟩

#guard mix.voices.length == 3
#guard mix.sample 12 ==
  [("music","theme",1),("music","docks",0),("weather","rain",1)]
#guard (mix.isolate "music").sample 13 ==
  [("music","theme",3/4),("music","docks",1/4)]
#guard mix.sample 16 == [("music","docks",1),("weather","rain",1)]

example : ∀ t, (mix.sample t).length ≤ 3 :=
  (mix.fits_iff 3).mp (by decide)
end AudioExamples.CrossfadeLoopingScenes
```

`LoopScene.crossfade` compiles a gain schedule for a nonempty overlap. Use the {ref "transitions-carry-loops-across-a-scene-change"}[immediate handoff] for a cut. The schedule visits channels in first occurrence order across the two scenes and takes the first key per channel in each scene. A changed channel carries the outgoing voice first. Channels present on only one side fade in or out. Sample before the start for the outgoing scene and at or after the stop for the incoming scene.

`LoopMix.fits_iff` proves that the number of planned voices is the exact capacity needed to play the entire schedule. It counts a voice even at zero gain. `sample_bounds` bounds every gain between zero and one. `LoopMix.crossfade_sum` proves unit total gain on each channel occupied on both sides. These are linear coefficients. Perceived loudness depends on the recordings. The plan assumes every voice plays and does not simulate stealing or device output.

### Interrupt a crossfade
%%%
tag := "audio-interrupt-a-crossfade"
%%%

The title track is still at `3/4` gain when the player backs out of the harbor. Returning to the title raises that voice from its current level. Switching to a third track instead requires a third voice.

Import `Gamelib.Presentation.LoopMix`.

```lean
namespace AudioExamples.InterruptACrossfade
open Gamelib

def music (song : String) : LoopScene String String := ⟨[("music",song)]⟩
def opening := (music "title").crossfade (music "harbor") ⟨4,8,by decide⟩
def back := opening.retarget (music "title") ⟨5,9,by decide⟩
def chase := opening.retarget (music "chase") ⟨5,9,by decide⟩

#guard back.voices.length == 2
#guard back.sample 7 == [("music","title",7/8),("music","harbor",1/8)]
#guard chase.sample 7 ==
  [("music","title",3/8),("music","harbor",1/8),("music","chase",1/2)]
#guard (chase.retarget {} ⟨7,9,by decide⟩).sample 9 == []
end AudioExamples.InterruptACrossfade
```

Pass the new fade window to `retarget`. Its start tick selects the snapshot of the previous mix. Sample the previous plan for earlier ticks. The replacement holds the snapshot before its start and reaches the target at its stop. To change direction again, call `LoopBlend.retarget` on the latest plan. Use nondecreasing start ticks for a chronological sequence.

`LoopMix.retarget_start` and `LoopBlend.retarget_start` prove that every channel/key pair retains its gain at the interruption. `LoopMix.level` reads a missing voice as zero. An abandoned voice already at zero releases its slot. An incoming voice reserves a slot immediately. `sample_nodup` rules out duplicate pairs and `fits_iff` gives the exact voice budget for the replacement. The model tracks gain and allocation. For playback positions, {ref "audio-resume-a-track-during-a-reversal"}[attach local cursors].

### Resume a track during a reversal
%%%
tag := "audio-resume-a-track-during-a-reversal"
%%%

At tick 4, the title track has already played 12 ticks. The harbor track starts at tick 4. Reversing at tick 7 keeps the title cursor. Waiting until tick 8 releases the title voice, so switching back then starts it at zero.

Import `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.ResumeATrackDuringAReversal
open Gamelib

def song (key : String) : LoopScene String String := ⟨[("music",key)]⟩
def fade := (song "title").crossfade (song "harbor") ⟨4,8,by decide⟩
def player := fade.playback (fun _ _ => {ticks := 12})

#guard player.sample 4 ==
  [("music","title",1,⟨12,false⟩),("music","harbor",0,⟨0,false⟩)]
#guard (player.retarget (song "title") ⟨7,9,by decide⟩).any fun back =>
  back.cursor? 8 ("music","title") == some ⟨16,false⟩ &&
    (back.cursor? 9 ("music","title")).map (fun c => (c.phase 8).val) == some 1
#guard (player.retarget (song "title") ⟨8,10,by decide⟩).any fun back =>
  back.cursor? 8 ("music","title") == some ⟨0,false⟩
end AudioExamples.ResumeATrackDuringAReversal
```

`LoopMix.playback` takes the outgoing and steady cursors at the first overlap tick. The default is zero. Each incoming voice starts at zero even if the callback supplies a different value. A running cursor advances one local tick per clock tick, including silent ticks while allocated. A paused cursor stays frozen while the fade clock advances.

`LoopPlayback.retarget` rejects a window that starts before the current segment. Use the previous segment to query earlier ticks. `sample` returns an empty list before the segment and `cursor?` returns `none` for a voice outside its allocation. `retarget_cursor` and `retarget_level` prove how cursor and gain carry across a switch. A cursor measures scheduled playback time. Device latency and seeking delays are outside this model.

### Pause one voice during a fade
%%%
tag := "audio-pause-one-voice-during-a-fade"
%%%

Hold the incoming track at tick 5. Its local clock stops at 1 while the fade continues to full gain. Resume at tick 9 and read the position two ticks later.

Import `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.PauseOneVoiceDuringAFade
open Gamelib

def track (key : String) : LoopScene String String := ⟨[("music",key)]⟩
def fade := (track "menu").crossfade (track "port") ⟨4,8,by decide⟩
def port (channel key : String) := channel == "music" && key == "port"

#guard (fade.playback.setPaused 5 port true).any fun held =>
  held.sample 6 == [("music","menu",1/2,⟨2,false⟩),("music","port",1/2,⟨1,true⟩)] &&
  held.sample 8 == [("music","port",1,⟨1,true⟩)] &&
  (held.setPaused 9 port false).any fun resumed =>
    resumed.cursor? 11 ("music","port") == some ⟨3,false⟩
end AudioExamples.PauseOneVoiceDuringAFade
```

`setPaused` selects allocated voices by channel and key. The gain is the scheduled coefficient, even for a paused voice. The command leaves the fade window and release times intact. A voice that loses its slot also loses its pause state. `setPaused_cursor` proves the change at the command tick and `setPaused_levels` proves that the remaining gain schedule stays the same.

Each successful command creates a snapshot with `since` equal to the command tick, even if the selection was empty. Apply commands at the same tick in call order. Both `setPaused` and `retarget` reject times earlier than `since`. Keep the previous snapshot for earlier queries. On the adjusted snapshot, `levels` and `sample` return empty lists before the command and `cursor?` returns `none`.

### Play an intro once
%%%
tag := "audio-play-an-intro-once"
%%%

A 12-tick clip plays ticks 0 through 2 once, then repeats ticks 3 through 7. The last four ticks stay unused while looping. Pass the local cursor to the loop so a reversal keeps the correct position even after several repeats.

Import `Gamelib.Presentation.Feedback`, `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.PlayAnIntroOnce
open Gamelib

def scene (key : String) : LoopScene String String := ⟨[("music",key)]⟩
def mix := (scene "title").crossfade (scene "port") ⟨4,8,by decide⟩
def play := mix.playback (fun _ _ => ⟨12,false⟩)

def titleTick (cut tick : Nat) : Option Nat := do
  let loopArea ← Audio.loopWindow? 12 3 8
  let back ← play.retarget (scene "title") ⟨cut,cut+2,by omega⟩
  let cursor ← back.cursor? tick ("music","title")
  return loopArea.loopTick cursor.ticks

#guard titleTick 7 9 == some 7
#guard titleTick 7 10 == some 3
#guard titleTick 8 9 == some 1
#guard (Audio.loopWindow? 12 3 13).isNone
end AudioExamples.PlayAnIntroOnce
```

At tick 7 the title voice still holds its slot. At tick 8 the slot has been released, so switching back starts the intro again. A missing voice and invalid metadata both return `none` in this example.

`Audio.loopWindow?` accepts exactly the points that pass `Audio.loopFits`. Use the same unit for the duration, both loop points and the cursor. `Audio.loopWindow_bounds` proves every mapped position lies inside the clip. `Window.loopTick_add` lets a player resume from a mapped position when it only needs the next position. Keep the original cursor for total elapsed time and {ref "assets-repeat-markers-after-an-intro"}[markers across repeated sections].

### Read music markers during a transition
%%%
tag := "audio-read-music-markers-during-a-transition"
%%%

The port track starts silently at tick 4. Pause just before its first beat at tick 5 and resume at tick 10. The beat now fires at tick 10. The outgoing menu track releases its slot at tick 8, so its next beat never fires.

Import `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.ReadMusicMarkersDuringATransition
open Gamelib

def track (key : String) : LoopScene String String := ⟨[("music",key)]⟩
def play := ((track "menu").crossfade (track "port") ⟨4,8,by decide⟩).playback
def region : Window := ⟨1,4,by decide⟩
def cues : Timeline Nat String := [⟨0,"intro"⟩,⟨1,"beat"⟩]
def port (channel key : String) := channel == "music" && key == "port"

#guard play.events ("music","menu") region cues 0 20 == [⟨4,"intro"⟩,⟨5,"beat"⟩]
#guard play.events ("music","port") region cues 4 5 == [⟨4,"intro"⟩]
#guard (play.setPaused 5 port true).any fun held =>
  held.events ("music","port") region cues 5 10 == [] &&
  (held.setPaused 10 port false).any fun resumed =>
    resumed.events ("music","port") region cues 10 14 == [⟨10,"beat"⟩,⟨13,"beat"⟩]
end AudioExamples.ReadMusicMarkersDuringATransition
```

`LoopPlayback.events` takes one channel and track, a {ref "assets-repeat-markers-after-an-intro"}[loop region and local markers], and a half-open range of global ticks. It returns global timestamps. Read the old snapshot up to each command tick and the new snapshot starting at that tick. A paused voice emits nothing. A running voice at zero gain still emits markers. Apply a separate gain rule if the effect depends on audibility.

`activeUntil` clips the query to the voice allocation before expanding repeats. `events_at` relates each batch to `cursor?` and `events_append` proves that splitting a query within one snapshot preserves the event list.

### Query a history of music commands
%%%
tag := "audio-query-a-history-of-music-commands"
%%%

Record each command when a later query may span several transitions. Here the port track pauses at tick 5, resumes at tick 10 and fades out from tick 12 to tick 15. One query covers the entire sequence.

Import `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.QueryAHistoryOfMusicCommands
open Gamelib

def scene (key : String) : LoopScene String String := ⟨[("music",key)]⟩
def port (c k : String) := c == "music" && k == "port"
def history : Option (LoopHistory String String) := do
  let fade := (scene "menu").crossfade (scene "port") ⟨4,8,by decide⟩
  let h ← fade.playback.history.setPaused 5 port true
  let h ← h.setPaused 10 port false
  h.retarget (scene "menu") ⟨12,15,by decide⟩

#guard history.any fun h =>
  let region : Window := ⟨1,4,by decide⟩
  let cues := [Timed.mk 0 "intro", Timed.mk 1 "beat"]
  let idx := h.index
  idx.cursor? 7 ("music","port") == some ⟨1,true⟩ &&
  idx.events ("music","port") region cues 0 20 ==
    [⟨4,"intro"⟩,⟨10,"beat"⟩,⟨13,"beat"⟩]
end AudioExamples.QueryAHistoryOfMusicCommands
```

Each command uses the latest state and rejects earlier ticks. Commands at the same tick run in call order. Only their final state owns that tick. Use `snapshot?` to inspect a past mix or `cursor?` for a single voice. Both return `none` before the first snapshot. `LoopHistory.events_at` identifies the markers at each tick and `events_append` preserves their order across query boundaries.

The underlying `SnapshotLog` works with any state that supplies a start tick. `push?` takes constant time for a constant-time start lookup. Queries scan from the newest snapshot back to the requested tick or interval start. `events` calls the supplied reader once per intersecting interval and joins the results in chronological order. Its proofs require the reader to report exactly the expected batch at each tick and to return events in time order.

### Index a fixed history
%%%
tag := "audio-index-a-fixed-history"
%%%

Use `LoopHistory.index` for repeated seeks, as in the example above. An index keeps the history it was built from. To record new commands, {ref "audio-extend-an-index-during-play"}[extend the index].

For other state types, supply the start tick as a function. This log stores a scene name at each change. The final command at tick 12 replaces the earlier one.

Import `Gamelib.Time.SnapshotLog`.

```lean
namespace AudioExamples.IndexAFixedHistory
open Gamelib

def scenes : Option (SnapshotLog (fun row : Nat × String => row.1)) := do
  let log : SnapshotLog (fun row : Nat × String => row.1) := .start (3,"menu")
  let log ← log.push? (12,"map")
  log.push? (12,"port")

#guard scenes.any fun log =>
  log.withIndex fun idx =>
    [2,3,11,12,50].map (fun t => (idx.snapshot? t).map Prod.snd) ==
      [none,some "menu",some "menu",some "port",some "port"]
end AudioExamples.IndexAFixedHistory
```

`SnapshotLog.withIndex` builds the index once outside the query loop. Each array entry points to an existing suffix of the history. For *n* snapshots, construction takes linear time and space. With constant-time start lookups, a point query takes logarithmic time. An interval query uses one binary search and visits the intersecting snapshots, plus the cost of reading and joining their events. `index_snapshot` and `index_events` prove equality with the direct queries for every tick and range.

### Extend an index during play
%%%
tag := "audio-extend-an-index-during-play"
%%%

Apply commands to the current index and keep the result for the next command. Here the incoming track pauses after one tick. The fade completes during the pause. At tick 12 the resumed track has advanced three ticks in total.

Import `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.ExtendAnIndexDuringPlay
open Gamelib

def song (id : Nat) : LoopScene Nat Nat := ⟨[(0,id)]⟩
def live : Option (LoopHistory.Index Nat Nat) := do
  let mix := (song 1).crossfade (song 2) ⟨4,8,by decide⟩
  let held ← mix.playback.history.index.setPaused 5 (fun _ k => k == 2) true
  let running ← held.setPaused 10 (fun _ k => k == 2) false
  running.retarget (song 3) ⟨12,15,by decide⟩

#guard live.any fun idx =>
  idx.cursor? 8 (0,2) == some ⟨1,true⟩ &&
  idx.cursor? 12 (0,2) == some ⟨3,false⟩ &&
  idx.cursor? 15 (0,2) == none
end AudioExamples.ExtendAnIndexDuringPlay
```

`LoopHistory.index_setPaused` and `index_retarget` prove that each command gives the same result as applying it to the history and rebuilding the index, including rejected commands. Use `toHistory` to recover the recorded states.

For arbitrary states, use `SnapshotLog.Index.push?` for a single update or `extend?` for a batch. Each later tick adds an entry. A matching tick replaces the last entry. An earlier tick rejects the entire batch. `index_extend` proves the result agrees with a sequence of ordinary log updates.

Lean can reuse the array when the update consumes the only reference to the index. Keeping another reference, for example to branch from the same history, can require a linear copy on the next write. Use `extend?` to pass the updated index directly to each successive write.

### Branch a replay at a command tick
%%%
tag := "audio-branch-a-replay-at-a-command-tick"
%%%

Try a different resume time while keeping the original replay. The port track pauses at tick 5. One run resumes at tick 10 and the other at tick 7.

Import `Gamelib.Presentation.LoopPlayback`.

```lean
namespace AudioExamples.BranchAReplayAtACommandTick
open Gamelib

def scene (id : Nat) : LoopScene Nat Nat := ⟨[(0,id)]⟩
def port (c k : Nat) := c == 0 && k == 2
def original : Option (LoopHistory Nat Nat) := do
  let mix := (scene 1).crossfade (scene 2) ⟨4,8,by decide⟩
  let held ← mix.playback.history.setPaused 5 port true
  held.setPaused 10 port false

#guard original.any fun h =>
  (h.index.fork? 3).isNone &&
  (h.index.fork? 5).any fun branch =>
    branch.cursor? 8 (0,1) == none &&
    branch.cursor? 10 (0,2) == some ⟨1,true⟩ &&
    (branch.setPaused 7 port false).any fun changed =>
      changed.cursor? 10 (0,2) == some ⟨4,false⟩ &&
      h.cursor? 10 (0,2) == some ⟨1,false⟩
end AudioExamples.BranchAReplayAtACommandTick
```

`fork?` keeps all commands through the cut tick, including the final state of any same-tick changes. A cut before the first state returns `none`. A fade already in progress continues on its original schedule. In the example, the menu track still releases at tick 8. The branch accepts commands from its last retained timestamp. To preserve the entire replay through the cut, schedule new commands strictly after it.

`SnapshotLog.fork?` scans past later commands. `SnapshotLog.Index.fork?` finds the same branch by binary search. Both return a log that shares the retained states. The music versions return a `LoopHistory`. Call `branch.index` to build an independent index for repeated seeks. `LoopHistory.fork_cursor` and `fork_events` prove that the unedited branch preserves cursors through the cut and events in ranges ending at or before `cut + 1`.

### Find the peak combined gain
%%%
tag := "audio-find-the-peak-combined-gain"
%%%

A steady loop plays under a cue that rises for four ticks and falls for six. The cue lasts only eight ticks, so the ramps overlap. The combined gain peaks at tick 5, between the start and end of both clips.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.FindThePeakCombinedGain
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
end AudioExamples.FindThePeakCombinedGain
```

Pass the durations from either voice policy. Each occurrence contributes its linear fade gain times its constant volume until playback ends. A cut stops the contribution immediately. Nonpositive volumes contribute zero. This sum measures a gain budget. Actual sample peaks depend on the source waveforms, phase and mixer processing. The calculation omits time-varying ducking.

`GainMix.total_trace` relates the sum to the voices playing at the sampled tick. `peakTick_spec` proves that the selected tick is the earliest maximum in the half-open query window. `peak_le_iff` proves that checking this peak against a limit covers every tick.

The search splits at starts and actual ends. Between those boundaries the sum has nonincreasing increments, so binary search locates the first maximum. Each sample visits the supplied voices. Restrict the input to the buses and occurrences of interest for large schedules.

## Change volume during a fade
%%%
tag := "audio-change-volume-during-a-fade"
%%%

A clip fades in over eight ticks. The player mutes it at tick 2 and restores the volume at tick 6. The fade continues during mute, so the gain at tick 6 is already `3/4`. The voice loses its channel at tick 10. Raising the volume then cannot bring it back.

Import `Gamelib.Time.LiveMix`.

```lean
namespace AudioExamples.ChangeVolumeDuringAFade
open Gamelib VoicePool GainMix

def clip : Voice String := ⟨0,"rain",⟨0,12,by decide⟩⟩
def played := [(clip,10)]
def ramp (_ : Voice String) : Fade := ⟨8,4⟩
def volume (level : Rat) (_ : Voice String) := level
def changes : Timeline Nat Rat := [⟨2,0⟩,⟨6,1⟩,⟨10,2⟩]

#guard liveTotal played ramp volume 1 changes 6 == 3/4
#guard liveTotal played ramp volume 1 changes 10 == 0
#guard livePeak played ramp volume 1 changes clip.slot == (8,1)
#guard liveFirstExcess played ramp volume 1 changes clip.slot (fun _ => 3/4) == some 7
end AudioExamples.ChangeVolumeDuringAFade
```

Pass the original voices and their played durations. The initial setting applies until the first change. Each assignment takes effect at its tick, with the last input winning ties. The setting can be a record of bus levels. The volume function chooses a level for each voice and the cap function chooses the limit for the current setting.

`livePeak_spec` proves the returned pair gives the earliest peak tick and its gain. `liveFirstExcess_spec` covers every tick in the half-open window. Equality with the cap is allowed. The checks divide the query at setting changes while preserving the original fade windows and interruption times. They assume volume changes leave channel allocation unchanged.

For other rules, `Timed.firstFailure?` combines checks that return the earliest failing absolute tick in each fixed-setting window. `Timed.firstFailure_spec` lifts their guarantees to the full query.

## Require uninterrupted playback across volume changes
%%%
tag := "audio-require-uninterrupted-playback-across-volume-changes"
%%%

A cue plays for ten ticks. The player mutes it at tick 3, restores half volume at tick 7 and raises it to full volume at tick 8. The cue meets a gain threshold of `1/2` for six ticks in total. Neither run lasts four ticks.

Import `Gamelib.Time.LiveMix`.

```lean
namespace AudioExamples.RequireUninterruptedPlaybackAcrossVolumeChanges
open Gamelib VoicePool GainMix

def cue : Voice String := ⟨0,"alert",⟨0,12,by decide⟩⟩
def changes : Timeline Nat Rat := [⟨3,0⟩,⟨7,1/2⟩,⟨8,1⟩]
def spans := liveRuns (fun _ => {}) (fun level _ => level)
  1 changes (cue,10) (1/2) cue.slot

#guard spans.map (fun s => (s.start,s.stop)) == [(0,3),(7,10)]
#guard Window.totalTicks spans == 6
#guard Window.continuous spans 3
#guard !Window.continuous spans 4
end AudioExamples.RequireUninterruptedPlaybackAcrossVolumeChanges
```

`liveRuns` clips each qualifying interval to the query window and the actual playback duration. It merges adjacent intervals, so raising the volume at tick 8 preserves the second run. A positive threshold excludes silence. A zero threshold includes muted ticks while the voice is playing. The check measures the individual voice's linear gain. It does not model masking by other sounds.

`liveTicks_eq` proves that summing the run lengths gives the same count as checking each tick. `liveContinuous_iff` characterizes the existence of a qualifying stretch of the requested length. Zero ticks always pass. For raw windows from other sources, call `Window.runs` first to merge overlaps and touching intervals.

## Keep dialogue above background music
%%%
tag := "audio-keep-dialogue-above-background-music"
%%%

Require the dialogue gain to be at least twice the combined background gain. Music rises from zero to full gain in six ticks, then fades out. At tick 3 the music reaches `1/2`, which still passes. At tick 4 it reaches `2/3`. The dialogue gain is 1, leaving a deficit of `1/3`.

Import `Gamelib.Time.MixBalance`.

```lean
namespace AudioExamples.KeepDialogueAboveBackgroundMusic
open Gamelib VoicePool GainMix

def scene : Window := ⟨0,12,by decide⟩
def speech : Voice String := ⟨0,"speech",scene⟩
def music : Voice String := ⟨1,"music",scene⟩
def fade (v : Voice String) : Fade := if v.task == "music" then ⟨6,6⟩ else {}
def levels (s : Rat) (v : Voice String) := if v.task == "music" then s else 1
def rule (_ : Rat) : Balance := {ratio := 2}
def check := firstDeficit fade [(speech,12)] [(music,12)] levels

#guard check 1 [] rule scene == some 4
#guard deficit fade [(speech,12)] [(music,12)] levels rule 1 4 == 1/3
#guard check 1 [⟨4,1/2⟩,⟨9,1⟩] rule scene == none
end AudioExamples.KeepDialogueAboveBackgroundMusic
```

The required foreground gain is `floor + ratio * background`. Use a positive floor to require a minimum even during silence. Supply separate lists of foreground and background voices paired with their actual played durations. Each entry contributes once, including duplicates. Both the rule and the levels can depend on the current setting.

`firstDeficit_spec` covers every tick of the half-open query, including gaps after an interruption. Restrict the query to the time when the dialogue must be present. The check compares linear gains. It cannot predict speech intelligibility or perceptual masking.

`Fade.knots` locates changes in ramp slope, including where overlapping ramps switch. `Fade.gain_linear` proves equal increments between those cuts inside an active slot. The search also splits at starts, stops and setting changes. For custom gain curves, `firstAbove_spec` requires a proof of discrete concavity between the supplied cuts.

## Find the loudest safe background mix
%%%
tag := "audio-find-the-loudest-safe-background-mix"
%%%

The dialogue gain is 1. Reserve a floor of `1/3` and require twice the background gain on top of that. Music peaks at 1, so a background multiplier of `1/3` uses the full allowance.

Import `Gamelib.Time.MixBalance`.

```lean
namespace AudioExamples.FindTheLoudestSafeBackgroundMix
open Gamelib VoicePool GainMix

def scene : Window := ⟨0,12,by decide⟩
def speech : Voice String := ⟨0,"speech",scene⟩
def music : Voice String := ⟨1,"music",scene⟩
def fade (v : Voice String) : Fade := if v.task == "music" then ⟨6,6⟩ else {}
def levels (_ : Unit) (_ : Voice String) : Rat := 1
def rule (_ : Unit) : Balance := {floor := 1/3, ratio := 2}
def fit (played : Nat) :=
  backgroundRange fade [(speech,played)] [(music,12)] levels () [] rule scene

#guard (fit 12).toOption.map (fun r => (r.first,r.last)) == some (0,1/3)
private def checkResult1 : Bool :=
  match fit 5 with
    | .error (_,tick) => 5 ≤ tick && tick < 12
    | .ok _ => false
#guard checkResult1
end AudioExamples.FindTheLoudestSafeBackgroundMix
```

Use `range.last` for the loudest safe background setting. The same multiplier applies to every background voice after each volume assignment. Foreground levels and channel allocation stay fixed. When the speech ends at tick 5, even muting the music leaves the foreground below its floor.

`backgroundRange_spec` covers all rational multipliers from 0 to 1, including both endpoints. An error gives two ticks whose requirements cannot both hold. They can coincide. Use `firstDeficit` to find the earliest failure for a specific mix.

`balanceLimits` checks the first and last tick of each interval with constant gain slopes. Each tick contributes a linear inequality. `LinearLimit.solve` also works on other design parameters. Supply a closed interval and rows of the form `⟨id, coefficient, cap⟩` to require `coefficient * x ≤ cap`. The result gives the full feasible interval or a conflicting pair of rows.

## Map a safe range to slider positions
%%%
tag := "audio-map-a-safe-range-to-slider-positions"
%%%

A menu divides full volume into nine equal steps. A background limit of `1/2` allows positions 0 through 4. The loudest allowed position gives `4/9`. Rounding up to 5 would exceed the limit.

Import `Gamelib.Time.MixBalance`.

```lean
namespace AudioExamples.MapASafeRangeToSliderPositions
open Gamelib VoicePool GainMix

def window : Window := ⟨0,10,by decide⟩
def speech : Voice String := ⟨0,"speech",window⟩
def music : Voice String := ⟨1,"music",window⟩
def menu := backgroundSlider (fun _ => {}) [(speech,10)] [(music,10)]
  (fun _ _ => 1) () [] (fun _ => {ratio := 2}) window 9

#guard menu == .positions 0 4
#guard (Slider.unit 9).value 4 == 4/9
end AudioExamples.MapASafeRangeToSliderPositions
```

`backgroundSlider_spec` distinguishes three outcomes.

:::table +header
*
  * Result
  * Meaning
*
  * `.positions lo hi`
  * Every menu index from lo through hi passes. All other indices are excluded.
*
  * `.between low high`
  * The rational interval is feasible, but the menu offers no value inside it.
*
  * `.conflict a b`
  * No multiplier from 0 to 1 meets both ticks' requirements, regardless of slider resolution.
:::

`Slider.unit n` offers positions 0 through n. With zero steps, the only position is mute. `Slider.value` clamps inputs above the last position. `positions` returns only actual menu indices.

If the scale has changed since the last save, {ref "controls-restore-a-setting-after-changing-slider-steps"}[restore the saved value]. For a custom scale, supply the origin, positive increment and step count. This speed control runs from `1/2` to `3/2` in increments of `1/8`. Preserve the player's saved position if possible. Otherwise move the fewest steps to reach an allowed speed.

Import `Gamelib.Core.Slider`.

```lean
namespace AudioExamples.MapASafeRangeToSliderPositions2
open Gamelib

def speed : Slider := ⟨1/2,1/8,8,by decide +kernel⟩
def allowed : Interval Rat := ⟨2/3,4/3,by decide +kernel⟩

#guard (speed.positions allowed).map (fun r => (r.first,r.last)) == some (2,6)
#guard speed.closest allowed 7 == some 6
#guard speed.value 6 == 5/4
#guard speed.closest allowed 4 == some 4
#guard speed.closest ⟨2/3,2/3,by decide +kernel⟩ 4 == none
end AudioExamples.MapASafeRangeToSliderPositions2
```

`positions_spec` proves the range includes exactly the allowed positions. `closest_spec` proves that every other permitted position requires more movement. Both operations use rational bounds and integer rounding, so the menu size does not determine the number of positions examined.

## Fit a mix to a gain limit
%%%
tag := "audio-fit-a-mix-to-a-gain-limit"
%%%

The design allows a combined linear gain of 5/4. At tick 3 the mix equals the limit. It first exceeds the limit at tick 4 and peaks at tick 5. Reduce both volumes by the same factor to keep their ratio.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.FitAMixToAGainLimit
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
end AudioExamples.FitAMixToAGainLimit
```

`fit` returns the largest multiplier from zero through one that meets the budget at every tick in the window. A silent mix keeps its original settings even with a zero budget. A negative limit returns `none`. `GainMix.fit_spec` proves that any larger multiplier up to one would exceed the limit at the original peak tick.

`firstExcess` searches progressively longer prefixes for the first strict violation. The gain itself can rise and fall repeatedly. Once a prefix contains a violation, all longer prefixes contain one too. `GainMix.firstExcess_spec` proves that all earlier ticks pass, or that the whole window passes when the result is `none`.

## Keep dialogue fixed while reducing music
%%%
tag := "audio-keep-dialogue-fixed-while-reducing-music"
%%%

A loud opening plays alone. Later, dialogue and music overlap. Keep dialogue at its original volume and adjust both music cues with a ten-step slider. The opening peaks at tick 0. Once the music is quieter, the overlap at tick 6 sets the limit.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.KeepDialogueFixedWhileReducingMusic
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
private def checkResult1 : Bool :=
  GainMix.fitSlider ds flat volume fixed 10 query (6/5) matches .ok 4
#guard checkResult1
def adjusted := GainMix.sliderVolume volume fixed 10 4
#guard GainMix.peakTick ds flat adjusted query == 6
#guard GainMix.peak ds flat adjusted query == 6/5
private def checkResult2 : Bool :=
  GainMix.fitSlider ds flat volume fixed 10 query (9/10) matches .error 6
#guard checkResult2
end AudioExamples.KeepDialogueFixedWhileReducingMusic
```

Settings run from zero through the supplied step count. At setting 4, the opening contributes 4/5. The later overlap contributes 1 from dialogue and 1/5 from music. A budget of 9/10 is impossible because the dialogue alone reaches 1.

`fitSlider` searches the settings by binary search and recomputes the peak for each candidate. `fitSlider_spec` proves that every setting up to the returned value fits and every higher setting in range fails. An error gives a tick where every setting exceeds the budget. Zero steps leaves only the mute setting for adjustable voices. Playback decisions remain fixed, so muted sounds still occupy their channels.

## Find the range that preserves required sounds
%%%
tag := "audio-find-the-range-that-preserves-required-sounds"
%%%

A warning must reach a gain of 3/20 for three ticks while dialogue plays at gain 1. The mix must stay at or below 6/5. Settings 3 and 4 work. Raising the warning threshold to 1/4 would require setting 5, which breaks the budget at tick 6.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.FindTheRangeThatPreservesRequiredSounds
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨6,10,by decide⟩⟩, ⟨(),"warning",⟨6,9,by decide⟩⟩]
def ds := (VoicePool.mk 2 (fun _ => 0)).durations () clips
def fixed (v : Voice String) := v.task == "line"
def volume (v : Voice String) : Rat := if fixed v then 1 else 1/2
def need (v : Voice String) := if fixed v then 0 else 3
def settings (threshold limit : Rat) :=
  GainMix.sliderRange ds (fun _ => {}) volume fixed 10 (fun _ => threshold)
    need ⟨6,10,by decide⟩ limit

#guard settings (3/20) (6/5) == .range 3 4
#guard settings (1/4) (6/5) == .tooQuiet 4 1 (some 6)
#guard settings 1 2 == .tooQuiet 10 1 none
#guard settings 0 (9/10) == .overBudget 6
end AudioExamples.FindTheRangeThatPreservesRequiredSounds
```

`sliderRange` checks the budget inside the query window. It counts qualifying ticks across each entire played occurrence, including ticks outside that window. Supply a duration entry for every required booking, even when it played for zero ticks. A zero requirement skips the duration check for that booking. A zero threshold counts silent playback.

`sliderRange_spec` proves both endpoints are inclusive and every valid setting lies between them. In `.tooQuiet high index next`, booking `index` misses its duration at every budget-safe setting. The optional tick shows where the next step exceeds the budget. It is absent when even full volume falls short. An `.overBudget` tick exceeds the limit at every setting.

## Set distance gain for a passing sound
%%%
tag := "audio-distance-gain"
%%%

A tram bell plays at its authored gain through one metre and falls silent at three metres. The listener stands two metres from the track. The tram moves from X = -2 to X = 4. How loud does the bell get?

Import `Gamelib.Presentation.SpatialAudio`.

```lean
namespace AudioExamples.Tram
open Gamelib

def curve : DistanceGain := ⟨1,3,by decide,by decide⟩
def bell : Audio String String Rat := ⟨"bell","street",4/5⟩
#guard (bell.spatial curve ⟨0,2,0⟩ ⟨0,0,0⟩).gain == 1/2

def scene : Assembly String String Unit :=
  [⟨⟨"listener","",()⟩,[⟨"track","tram"⟩]⟩,⟨⟨"tram","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "listener","track","tram" => some {
      start := {socket := {position := ⟨-2,2,0⟩}}, socketEnd := ⟨4,2,0⟩ }
  | _,_,_ => none

def path : SpatialAudio String := {curve, source := ["track"], listener := []}
#guard (path.sample scene "listener" (Assembly.slideFrames motion 0)).toOption == some (1/8)
#guard (path.peak scene "listener" motion).toOption == some (1/3,5/8)
end AudioExamples.Tram
```

{name Gamelib.DistanceGain}`DistanceGain` uses linear gain multipliers. Between the two radii the multiplier decreases linearly with squared distance. At two metres it equals (9 − 4) / (9 − 1) = 5/8. {name Gamelib.Audio.spatial}`Audio.spatial` multiplies the authored gain by this factor and preserves the clip and bus. Use {name Gamelib.DistanceGain.check}`DistanceGain.check` for runtime inputs. The inner radius must be nonnegative and smaller than the outer radius.

{name Gamelib.SpatialAudio.sample}`SpatialAudio.sample` resolves both paths under the same root. The local points default to the model origins. A left placement error identifies the source path and a right error identifies the listener path.

{name Gamelib.SpatialAudio.peak}`SpatialAudio.peak` returns a fraction of the {ref "assets-slide-contact"}[linear slide] and the distance multiplier there. The bell reaches a gain of 1/2 one third of the way through. If several fractions share the peak, the result selects the closest approach. {name Gamelib.SpatialAudio.reaches_iff}`SpatialAudio.reaches_iff` checks a threshold on the multiplier. Fades, occlusion and bus volume are separate inputs to the final mix.

## Muffle a sound behind a door
%%%
tag := "audio-barriers"
%%%

A chime sits four units from the listener. A door transmits half the gain and a curtain transmits three quarters. Both lie inside the full-gain radius. Opening the door removes its box from the scene.

Import `Gamelib.Presentation.SpatialAudio`.

```lean
namespace AudioExamples.Door
open Gamelib

def room : Assembly String String Unit :=
  [⟨⟨"listener","",()⟩,[⟨"hall","chime"⟩]⟩,⟨⟨"chime","",()⟩,[]⟩]

def joint : String → String → String → Option Joint3
  | "listener","hall","chime" => some {socket := {position := ⟨4,0,0⟩}}
  | _,_,_ => none

def sound : SpatialAudio String :=
  {curve := {inner := 4, outer := 8}, source := ["hall"], listener := []}

def door : AudioBarrier :=
  {bounds := ⟨⟨1,-1,-1⟩,⟨2,1,1⟩⟩, transmission := 1/2}
def curtain : AudioBarrier :=
  {bounds := ⟨⟨3,-1,-1⟩,⟨3,1,1⟩⟩, transmission := 3/4}

#guard (sound.through room "listener" joint {} [door,curtain]).toOption == some (3/8)
#guard (sound.through room "listener" joint {} [curtain]).toOption == some (3/4)
#guard (AudioBarrier.crossings [door,curtain] ⟨4,0,0⟩ ⟨0,0,0⟩).map
  (fun row => (row.2.first,row.2.last)) == [(1/2,3/4),(1/4,1/4)]
end AudioExamples.Door
```

{name Gamelib.SpatialAudio.through}`SpatialAudio.through` places the source and listener using the supplied root pose. It multiplies the {ref "audio-distance-gain"}[distance gain] by the transmission of each intersected world-space box. Each list entry contributes once, including duplicates. The model covers the direct path only. It omits reflections, diffraction and frequency filtering.

{name Gamelib.AudioBarrier.crossings}`AudioBarrier.crossings` reports fractions along the segment from source to listener in input order. {name Gamelib.Box3.clipSegment}`Box3.clipSegment` includes both endpoints and all faces. A planar curtain or a single grazing contact can therefore reduce the gain. Use the same length unit for integer box corners and rational source and listener positions.

## Pan a sound as the listener turns
%%%
tag := "audio-stereo-pan"
%%%

A bell hangs two units to the listener's right. A screen transmits half its gain. The pan reaches a single channel at four units, so the right channel receives three quarters of the transmitted gain. Turning the listener around swaps the channels.

Import `Gamelib.Presentation.SpatialAudio`.

```lean
namespace AudioExamples.Turn
open Gamelib

def scene : Assembly String String Unit :=
  [⟨⟨"room","",()⟩,[⟨"sound","bell"⟩,⟨"view","head"⟩]⟩,
   ⟨⟨"bell","",()⟩,[]⟩,⟨⟨"head","",()⟩,[]⟩]

def joints (turn : Rotation3) : String → String → String → Option Joint3
  | "room","sound","bell" => some {socket := {position := ⟨2,0,0⟩}}
  | "room","view","head" => some {socket := {rotation := turn}}
  | _,_,_ => none

def path : SpatialAudio String :=
  {curve := {inner := 2, outer := 5}, source := ["sound"], listener := ["view"]}
def screen : AudioBarrier :=
  {bounds := ⟨⟨1,-1,-1⟩,⟨1,1,1⟩⟩, transmission := 1/2}
def channels (turn : Rotation3) :=
  (path.stereo scene "room" (joints turn) {} [screen] {width := 4}).toOption

#guard channels .identity == some ⟨1/8,3/8⟩
#guard channels {q := ⟨0,0,1,0⟩} == some ⟨3/8,1/8⟩
end AudioExamples.Turn
```

{name Gamelib.StereoPan}`StereoPan` uses the source's lateral offset from the listening point along the listener's local X axis. Positive X points right. A centered source splits evenly. At or beyond the positive width, the entire signal goes right. Set the width in the same length unit as the model coordinates.

{name Gamelib.SpatialAudio.stereo}`SpatialAudio.stereo` applies {ref "audio-barriers"}[distance and barrier attenuation] before panning. {name Gamelib.SpatialAudio.stereo_total}`stereo_total` proves the two linear gains sum to the mono multiplier. The model omits differences in arrival time. The sum of squared gains can vary with position.

## Schedule sound arrivals at both ears
%%%
tag := "audio-ear-arrivals"
%%%

A chime sounds at tick 20, two units to the listener's right. Each ear sits half a unit from the listening point. The sound travels half a unit per tick. The right ear receives the signal three ticks later and the left ear five ticks later.

Import `Gamelib.Presentation.SpatialAudio`.

```lean
namespace AudioExamples.Ears
open Gamelib

def sound : SoundTravel := {speed := 1/2, halfSpan := 1/2}
#guard sound.delay ⟨0,0,0⟩ == 0
#guard sound.delay ⟨1,1,0⟩ == 3
#guard sound.arrivals ⟨2,0,0⟩ 20 == ⟨25,23⟩

def room : Assembly String String Unit :=
  [⟨⟨"room","",()⟩,[⟨"source","chime"⟩,⟨"view","head"⟩]⟩,
   ⟨⟨"chime","",()⟩,[]⟩,⟨⟨"head","",()⟩,[]⟩]

def frames (turn : Rotation3) : String → String → String → Option Joint3
  | "room","source","chime" => some {socket := {position := ⟨2,0,0⟩}}
  | "room","view","head" => some {socket := {rotation := turn}}
  | _,_,_ => none

def path : SpatialAudio String :=
  {curve := {inner := 2, outer := 5}, source := ["source"], listener := ["view"]}
def times (turn : Rotation3) :=
  (path.arrivals room "room" (frames turn) {} sound 20).toOption

#guard times .identity == some ⟨25,23⟩
#guard times {q := ⟨0,0,1,0⟩} == some ⟨23,25⟩
end AudioExamples.Ears
```

{name Gamelib.SoundTravel.delay}`SoundTravel.delay` returns the first elapsed tick when the wave covers the distance. {name Gamelib.SoundTravel.delay_le_iff}`delay_le_iff` compares squared distances, so an arrival exactly on a tick needs no extra tick. Use a positive speed in model units per tick. The default ear offset is zero.

{name Gamelib.SpatialAudio.arrivals}`SpatialAudio.arrivals` returns absolute ticks in left, right order. It uses the emission pose and the listener's local X axis. Both positions stay fixed during propagation. A silent path still has geometric arrival times. Use {ref "audio-stereo-pan"}[stereo gain] to decide how much signal reaches each channel.

## Catch a moving listener between ticks
%%%
tag := "audio-moving-listener"
%%%

A pulse starts one unit to the right of a listener. The wave expands one unit per tick. The listener moves right three units per tick, enters the wave at 1/4 tick and leaves at 1/2 tick. Checking positions only at integer ticks misses the encounter.

Import `Gamelib.Presentation.SpatialAudio`.

```lean
namespace AudioExamples.Moving
open Gamelib

def pulse : SoundTravel := {speed := 1, halfSpan := 1/2}
def offset : Vector3 := ⟨1,0,0⟩

#guard pulse.movingDelay offset ⟨3,0,0⟩ 10 == some (1,3/8)
#guard pulse.movingDelay offset ⟨-1,0,0⟩ 10 == none
#guard pulse.movingArrivals offset ⟨0,0,0⟩ 20 1 == (none,some 21)

-- Squared separation minus squared wave radius.
def gap : Quadratic := ⟨8,-6,1⟩
#guard gap.value 0 > 0 && gap.value 1 > 0
#guard gap.firstNonpositive 10 == some (1,3/8)
end AudioExamples.Moving
```

{name Gamelib.SoundTravel.movingDelay}`SoundTravel.movingDelay` takes the initial offset from the listener to the emission point, the listener velocity in units per tick and an inclusive deadline in elapsed ticks. It returns the first tick by which contact occurred and a rational time in range. The witness 3/8 minimizes the squared gap through tick 1. Entry occurred earlier. A result of `none` rules out contact through the deadline.

{name Gamelib.Quadratic.firstNonpositive}`Quadratic.firstNonpositive` uses binary search on integer deadlines. Each check minimizes the quadratic from time zero through that deadline. This also covers equal speeds, which cancel the quadratic term.

{name Gamelib.SoundTravel.movingArrivals}`SoundTravel.movingArrivals` uses listener coordinates and returns absolute ticks for each ear independently. {name Gamelib.SpatialAudio.movingArrivals}`SpatialAudio.movingArrivals` resolves the emission pose and accepts world-space velocity. The listener translates at constant velocity with fixed orientation. The wave stays centered at the emission point. Zero velocity agrees with the {ref "audio-ear-arrivals"}[stationary calculation] through the supplied deadline.

## Schedule a cue while a moving sound exceeds a level
%%%
tag := "audio-distance-window"
%%%

A tram passes a listener from tick 100 through tick 112. A visual cue should appear while the distance multiplier is at least 1/2. At ticks 102 and 106 the multiplier is exactly 1/2.

Import `Gamelib.Presentation.SpatialAudio`.

```lean
namespace AudioExamples.TramCue
open Gamelib

def scene : Assembly String String Unit :=
  [⟨⟨"listener","",()⟩,[⟨"track","tram"⟩]⟩,⟨⟨"tram","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "listener","track","tram" => some {
      start := {socket := {position := ⟨-2,2,0⟩}}, socketEnd := ⟨4,2,0⟩ }
  | _,_,_ => none

def path : SpatialAudio String :=
  {curve := {inner := 1, outer := 3}, source := ["track"], listener := []}

def cue (level : Rat) (strict : Bool) :=
  (path.gainWindow scene "listener" motion 100 12 level strict).toOption.map
    (fun result => result.map fun w => (w.start,w.stop))

#guard cue (1/2) false == some (some (102,107))
#guard cue (1/2) true == some (some (103,106))
#guard cue 0 false == some (some (100,113))
#guard cue 0 true == some (some (100,109))
#guard cue 1 false == some none
end AudioExamples.TramCue
```

{name Gamelib.SpatialAudio.gainWindow}`SpatialAudio.gainWindow` returns a playback window with an exclusive stop. The default comparison includes equality. Set `strict` to `true` with a zero threshold to exclude silence. A zero-duration slide samples the start once. A valid slide with no qualifying sample returns `.ok none`. Missing mounts return placement errors.

{name Gamelib.SpatialAudio.gainWindow_iff}`gainWindow_iff` relates each tick to the {ref "audio-distance-gain"}[distance multiplier] before clip gain and mixing. Two binary searches locate the window on the {ref "assets-slide-contact"}[linear slide]. A peak between samples can fall outside every qualifying tick.

## Require playback above a gain threshold
%%%
tag := "audio-require-playback-above-a-gain-threshold"
%%%

The intro starts at tick 1 and takes four ticks to reach full gain. At tick 3 its gain reaches one half. A higher-priority cue starts at tick 4. With one voice the intro gets just one tick at or above half gain. Two voices let it play all five qualifying ticks.

Import `Gamelib.Time.Fade`.

```lean
namespace AudioExamples.RequirePlaybackAboveAGainThreshold
open Gamelib

def tracks : List (Booking Unit Nat) := [
  ⟨(),0,⟨1,8,by decide⟩⟩,⟨(),1,⟨4,10,by decide⟩⟩]
def fade (v : VoicePool.Voice Nat) : Fade := if v.task == 0 then ⟨4,2⟩ else {}
def threshold (_ : VoicePool.Voice Nat) : Rat := 1/2
def requirement (n : Nat) :=
  VoicePool.gainMinimum fade threshold (fun v => if v.task == 0 then n else 0)

#guard ((VoicePool.mk 1 id).gainDurations () tracks fade threshold).map Prod.snd == [1,6]
private def checkResult1 : Bool :=
  match VoicePool.minimumFor () tracks (requirement 2) id with
    | .ok 2 => true
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match VoicePool.minimumFor () tracks (requirement 6) id with
    | .error v => v.index == 0
    | _ => false
#guard checkResult2
end AudioExamples.RequirePlaybackAboveAGainThreshold
```

`gainDurations` counts consecutive qualifying ticks for each occurrence in booking order. It uses the scheduled ramps even if playback ends early. `gainDurations_iff` identifies the exact ticks when the voice is playing and its gain reaches the threshold. A threshold of zero includes silent ticks. A threshold above one yields zero ticks.

Use `gainMinimum` with `minimumFor` or `Scenario.minimum`. The conversion includes time spent below the threshold during the rise. If the requested count exceeds what the full window can provide, `Fade.requiredTicks` returns one tick more than the booking length so that the check fails for any pool size. `meets_gainMinimum_iff` proves the conversion for all bookings on the bus.

For a single sound or effect, `fade.gainTicks window level played` computes the count from the number of ticks played. It rounds the rising threshold up to the first qualifying tick and includes the last qualifying tick on the falling ramp. The calculation uses exact rational arithmetic without sampling each tick.

## Protect dialogue and replace the oldest ambience
%%%
tag := "audio-protect-dialogue-and-replace-the-oldest-ambience"
%%%

Keep two voices on the effects bus. When another sound arrives, replace wind first, then music. Protect every other sound. If both voices are protected, reject the arrival.

Import `Gamelib.Time.VoiceStealing`.

```lean
namespace AudioExamples.ProtectDialogueAndReplaceTheOldestAmbience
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
end AudioExamples.ProtectDialogueAndReplaceTheOldestAmbience
```

`score incoming incumbent` returns `none` to protect a voice or `some n` to allow replacement. The lowest score goes first. Ties favor removing the earliest start, then the earliest booking. To require a more important arrival, return `none` whenever the incumbent has equal or higher priority.

At each start tick the policy releases expired voices, then handles arrivals in booking order. A later arrival can displace one from the same tick. The frame lists only the final survivors in start order and records losses in decision order. Interrupted sounds never resume. Use {ref "text-end-captions-when-a-voice-is-replaced"}[the resulting durations to check captions]. For simultaneous selection by fixed priority, use {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[the batch policy].

`Stealing.victim_spec` and `replace_oldest` characterize the removed voice and the order of survivors. `keep_protected` proves that one admission preserves protected voices. `frames_bound` proves that no frame exceeds the limit.

## Size a pool with protected voices
%%%
tag := "audio-size-a-pool-with-protected-voices"
%%%

Music starts first. An alert can replace it, but the dialogue that follows cannot replace the alert. One voice drops the dialogue at tick 3. Two voices play the alert and dialogue in full. Preserving the music too would require three.

Import `Gamelib.Time.VoiceStealing`.

```lean
namespace AudioExamples.SizeAPoolWithProtectedVoices
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"music",⟨0,9,by decide⟩⟩,⟨(),"alert",⟨2,6,by decide⟩⟩,
   ⟨(),"dialogue",⟨3,8,by decide⟩⟩]

def replaceMusic (_ incumbent : Voice String) : Option Nat :=
  if incumbent.task == "music" then some 0 else none

def need (v : Voice String) :=
  if v.task == "music" then 0 else v.slot.stop - v.slot.start

def one : Stealing String := ⟨1,replaceMusic⟩

#guard (one.shortfalls () clips need).map (fun row => (row.1.task,row.2)) ==
  [("dialogue",0)]
#guard (Stealing.minimumFor () clips need replaceMusic).toOption == some 2
#guard required () clips == 3
private def checkResult1 : Bool :=
  match Stealing.minimumFor () clips (fun _ => 5) replaceMusic with
    | .error v => v.index == 1
    | .ok _ => false
#guard checkResult1

-- Preserve an intentional cut in the music at tick 3.
#guard Stealing.leastForDurations () clips replaceMusic
  (fun rows => rows.map Prod.snd == [3,4,5]) == some 2
end AudioExamples.SizeAPoolWithProtectedVoices
```

`Stealing.shortfalls` pairs each missed booking with its actual playback length. A zero minimum waives the requirement while the booking still competes for a voice. A protected voice can still fail to start if the pool is full.

`Stealing.minimumFor_spec` proves that the returned capacity is the smallest one that keeps every required tick in the playback snapshots. An error identifies the first booking whose minimum exceeds its duration, in input order on the chosen bus. The check measures time occupying a voice. Use {ref "audio-require-playback-above-a-gain-threshold"}[gain thresholds] for volume requirements.

Use `Stealing.leastForDurations` for a condition that can fail again at higher capacity. Here three voices let the music play past the intended cut. The search reuses the same arrival batches and tests capacities from zero through peak demand. `Stealing.durations_full` proves that larger pools have identical durations, so `none` rules out every capacity.

# Selection and scheduling
%%%
tag := "audio-selection-and-scheduling"
%%%

## Choose effects under a shared budget
%%%
tag := "audio-choose-effects-under-a-shared-budget"
%%%

Use `Capacity.select` when the first effect in priority order must play if it fits. Use `Capacity.allocate` when you want the greatest total value across the effects you play together.

This pool has ten units. Each pair gives the cost and value of one effect. The first effect costs six and scores nine. The other two fit together and score fourteen.

Import `Gamelib.Time.Allocation`.

```lean
namespace AudioExamples.ChooseEffectsUnderASharedBudget
open Gamelib

def effects : List (Nat × Int) := [(6,9),(5,7),(5,7)]
def pool : Capacity (Nat × Int) := ⟨10,Prod.fst⟩

#guard pool.select effects == [(6,9)]
#guard (pool.allocate Prod.snd effects).tasks == [(5,7),(5,7)]

def options := pool.frontier Prod.snd effects
#guard options.map (fun p => (p.used,p.score)) == [(0,0),(5,7),(6,9),(10,14)]
#guard (Capacity.Allocation.atMost options 7).tasks == [(6,9)]
end AudioExamples.ChooseEffectsUnderASharedBudget
```

Each occurrence can play once. The result keeps input order and reports `tasks`, `used` and `score`. Equal scores favor lower cost. If both match, the first differing input goes to the selection that includes it. This can include a free effect worth zero. Values are signed integers and costs are natural numbers.

For several budgets, compute `frontier` once at the largest limit. It lists the cheapest way to reach each improvement in score. Pass that list in order to `Allocation.atMost`. The search merges candidates by cost and discards choices that cannot improve the score. Its work depends on how many cost and score combinations survive each step. Large numbers of distinct tradeoffs can still make the search expensive.

`allocate_optimal` proves the budget, maximum score and minimum cost at that score. `frontier_optimal` gives the same guarantees for every smaller budget. `select_le_allocate` compares the score with any priority ordering. These guarantees cover one decision with additive values. For successive decisions, decide which tasks may stop or resume before building the next candidate list.

## Schedule uninterrupted clips on one channel
%%%
tag := "audio-schedule-uninterrupted-clips-on-one-channel"
%%%

Use `Booking.schedule` when every selected clip must play from its fixed start to its fixed stop. The recap occupies the whole eight-tick window and scores eight. The intro and exit share a boundary at tick four and score nine together.

Import `Gamelib.Time.Playback`.

```lean
namespace AudioExamples.ScheduleUninterruptedClipsOnOneChannel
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
end AudioExamples.ScheduleUninterruptedClipsOnOneChannel
```

Pass a signed value per booking and the owner of the resource. You can supply bookings in any order. The result lists the selected occurrences in playback order. Use separate calls for independent channels. Each channel allows one active booking at a time.

The scheduler sorts the start and stop events and scans backward. At each start, it compares skipping the clip with taking it plus the best schedule available at its stop. On equal totals it skips the current candidate. For equal starts the scan visits later input entries first. An empty schedule scores zero.

`Booking.schedule_optimal` proves that the result uses available occurrences, respects every selected window and scores at least as much as any compatible subset for the owner. `Booking.schedule_single` bounds the active count at every tick.

When all clips have equal value and the bus has a fixed number of channels, use {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[`Window.select`]. Pass `Booking.slot` and filter the input to one bus before selection. Use `Booking.channels` to assign the retained clips to channels.

## Maximize playback value across a fixed channel pool
%%%
tag := "audio-maximize-playback-value-across-a-fixed-channel-pool"
%%%

Use `Booking.scheduleWithin` when each clip has a score and can use any channel on its bus. Each selected clip needs one channel throughout its window.

With two channels, assigning the opening and closing cues to the first channel scores 16. The middle cues overlap, so the second channel can play only one of them for another 4. Planning both channels together scores 24. Put the opening and the second middle cue on one channel, then the first middle cue and the closing on the other.

Import `Gamelib.Time.WeightedAdmission`.

```lean
namespace AudioExamples.MaximizePlaybackValueAcrossAFixedChannelPool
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
end AudioExamples.MaximizePlaybackValueAcrossAFixedChannelPool
```

The scheduler ignores other buses and clips with nonpositive scores. A zero-channel pool scores zero. Use `Booking.channels` for playback order. The entry order and the choice among tied maxima are unspecified.

`scheduleWithin_optimal` proves the score is maximal over all feasible subsets, including repeated occurrences. `scheduleWithin_channels` proves that the channel assignment uses each selected occurrence once, respects the channel count and plays each row in chronological order.

When all positive clips fit, the scheduler keeps them all. Otherwise it starts a new group whenever all earlier clips end at or before the next start. If every clip in a group shares a tick, the scheduler takes the highest scores up to the channel limit.

For other groups, it keeps the best score for each distinct list of active end times. The number of lists can grow exponentially when many overlapping clips have different end times. For one channel, use {ref "audio-schedule-uninterrupted-clips-on-one-channel"}[the single-channel scheduler]. For equal scores, use {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[maximum-count selection].

## Play every clip with the fewest channels
%%%
tag := "audio-play-every-clip-with-the-fewest-channels"
%%%

Use `Booking.channels` when each booking needs one interchangeable channel for its whole window. In this queue, the chime overlaps both lines. The two lines can reuse the same channel because one ends when the next begins.

Import `Gamelib.Time.Channels`.

```lean
namespace AudioExamples.PlayEveryClipWithTheFewestChannels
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
end AudioExamples.PlayEveryClipWithTheFewestChannels
```

Each inner list gives one channel in playback order. The algorithm processes bookings by decreasing stop time, visiting equal stops in reverse input order. It uses the first channel with room before its earliest booking and opens a channel only when all existing channels are busy. For an empty pool you get an empty list.

`channels_packing` proves that every occurrence for the owner appears exactly once, including duplicates. `channels_order` proves chronological order. `channels_minimal` rules out a packing with fewer channels. Use `channels_fit_iff` to check an existing channel limit against the unit-cost overload report. These guarantees assume fixed windows, one channel per booking and no restrictions on which channel can play a clip.

# Routing and reassignment
%%%
tag := "audio-routing-and-reassignment"
%%%

## Route clips to eligible channels
%%%
tag := "audio-route-clips-to-eligible-channels"
%%%

Two channels can carry two clips at once. A long clip can use either channel, but it must keep that channel throughout playback. A short clip needs the left channel in the first half and another needs the right channel in the second half. The long clip has nowhere to play.

Import `Gamelib.Time.Routing`.

```lean
namespace AudioExamples.RouteClipsToEligibleChannels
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
private def checkResult1 : Bool :=
  match Booking.routePinned allowed [long,long,extra]
      [(2,"right"),(0,"left"),(1,"left")] with
    | .conflict pins => pins == [(0,"left"),(1,"left")]
    | _ => false
#guard checkResult1
end AudioExamples.RouteClipsToEligibleChannels
```

List eligible channels in preference order. `routeChannels` returns one booking and channel pair per input occurrence in input order. A channel can start another clip at the previous clip's stop. Equal channel IDs refer to the same resource across the entire input. For independent pools, include the pool ID in the channel ID or pass separate queues.

Use `channelOptions` to check which channels a booking can use in a complete routing. The long clip allows either channel on its own. With the early clip present, only the right channel works. A missing index gives `none`. An existing index in an impossible queue gives `some []`. Indices start at zero and distinguish repeated bookings.

Use `routeOn` to pin one occurrence and get a complete routing. The theorem `channelOptions_routeOn` proves that every listed channel has such a witness and that no other channel works. Options at different indices may require different routings. Use `classifyChannels` for the whole queue. It returns `.impossible`, `.unique pairs` or `.multiple first second` with two distinct routings.

Use `routePinned` to fix several channels at once. It keeps all bookings and isolates conflicting (index, channel) requests. Here the first two clips overlap. Both need the left channel under the requested pins. The third clip can keep its requested channel. `routePinned_sound` proves the guarantees for each result.

`routeChannels_valid` proves eligibility and freedom from overlaps. `routeChannels_none_iff` rules out every assignment when the search returns `none`. Use `channelConflict` to isolate a failing sublist. By `channelConflict_minimal`, removing any occurrence from it restores feasibility. Other conflicts may remain in the full queue. The sublist can depend on input order and can be larger than another conflict.

For other choices, use `Assignment.solve compatible rows`. Supply a list of candidates for each row. The predicate receives the earlier choice first for each pair. The search removes incompatible candidates from later rows and backtracks if necessary. Worst-case work grows exponentially. Conflict isolation can repeat the search once per input. For interchangeable channels, use {ref "audio-play-every-clip-with-the-fewest-channels"}[`Booking.channels`].

## Keep channel changes within budget
%%%
tag := "audio-keep-channel-changes-within-budget"
%%%

A four-second line overlaps two consecutive two-second cues. All three prefer the left channel. Moving the line costs five points. Moving both cues costs six. A final cue starts when the line ends and must stay on the left.

Import `Gamelib.Time.Routing`.

```lean
namespace AudioExamples.KeepChannelChangesWithinBudget
open Gamelib

abbrev Clip := Booking Unit String
def clips : List Clip :=
  [⟨(),"line",⟨0,4,by decide⟩⟩, ⟨(),"early",⟨0,2,by decide⟩⟩,
   ⟨(),"late",⟨2,4,by decide⟩⟩, ⟨(),"final",⟨4,5,by decide⟩⟩]
def channels (_ : Clip) := ["left","right"]
def cost (request : Nat × String) := if request.1 == 0 then 5 else 3
def fixed := [(3,"left")]
def prefs := [(0,"left"),(1,"left"),(2,"left")]

private def checkResult1 : Bool :=
  match Booking.routePreferred channels cost clips fixed prefs with
    | .assigned pairs missed total =>
      pairs.map Prod.snd == ["right","left","left","left"] &&
      missed == [(0,"left")] && total == 5
    | _ => false
#guard checkResult1
#guard (Booking.routeWithin channels cost clips fixed prefs 4).isNone
#guard (Booking.routeWithin channels cost clips fixed prefs 5).map Prod.snd == some 5
end AudioExamples.KeepChannelChangesWithinBudget
```

Use zero-based booking indices for both lists. Each missed preference incurs its own cost. A channel outside a booking's eligible list makes a fixed pin impossible. As a preference it always incurs its cost. An out-of-range index in either list gives `.invalidRow` before the feasibility check. For `.impossible`, use `routePinned` with the fixed pins to diagnose the conflict.

`routePreferred_sound` proves that the routing keeps all bookings and fixed pins, reports the exact missed preferences and minimizes their total cost. Use `routeWithin` to start the search with an inclusive budget. It returns `some (pairs, total)` for a minimum-cost routing or `none` for invalid indices, infeasibility or insufficient budget. The theorems `routeWithin_valid` and `routeWithin_iff` cover these guarantees.

See {ref "text-check-captions-against-audible-playback"}[caption timing] to compare subtitles with actual playback after interruptions.
